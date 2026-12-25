package bedrock;

import java.time.Instant;
import java.time.ZoneOffset;
import java.time.format.DateTimeFormatter;
import java.time.temporal.ChronoUnit;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.TimeUnit;

/**
 * Structured performance + stage trace for the bedrock seed cracker.
 *
 * <p>Records go through the mod's existing logger ({@link BedrockSeed#LOGGER}), so Minecraft's
 * own Log4j pipeline (console and {@code logs/latest.log}, including its rotation and
 * buffering) is the only channel; this class writes no files and no raw stdout/stderr.
 * Each event is one INFO message: {@code BEDROCK_PERF } followed by one compact JSON object.
 * A finished run ends with one {@code BEDROCK_PERF_SUMMARY } message holding the run-level
 * aggregates; detailed arrays (bulk candidates, hits, world seeds) are only in the streamed
 * events.
 *
 * <p>Default volume is bounded: stage/timing/aggregate events plus one bulk
 * {@code beam_candidates} record per beam search. Per-candidate {@code candidate_found}
 * events exist only when explicitly opted in via {@code BEDROCKSEED_CANDIDATES=full}.
 *
 * <p>This class still owns the headless timeout state and the terminal outcome; autoexit is
 * requested by the caller through {@link AutoExit} after {@link #finish} returns true.
 */
public final class PerfTrace {
    public static final String PREFIX = "BEDROCK_PERF ";
    public static final String SUMMARY_PREFIX = "BEDROCK_PERF_SUMMARY ";
    public static final int SCHEMA_VERSION = 2;
    private static final DateTimeFormatter RUN_ID_FMT =
        DateTimeFormatter.ofPattern("yyyyMMdd'T'HHmmssSSS'Z'").withZone(ZoneOffset.UTC);
    /** SIMD lanes per counted batch in the K / VM skip kernels (native SIMD_BITS). */
    private static final long KERNEL_SIMD_LANES = 512L;
    /** Cover units per block in the K / VM skip kernels (native wide NT). */
    private static final long KERNEL_UNITS_PER_BLOCK = 64L;
    /** blocks_per_type of a complete K / VM cover (native wide MAX_BLOCKS). */
    private static final long KERNEL_FULL_BLOCKS = 1L << 15;

    private static PerfTrace I;

    private final long startMonoNs;
    private final long startEpochMs;
    private final String startUtc;
    private final String runId;

    private final String modVersion;
    private final String minecraftVersion;
    private final String kernelRequested;
    private final String beamMode;
    private final boolean earlyStop;
    private final int threads;
    private final int mode;
    private final int timeoutSeconds;
    private final int milestone;
    private final String candidateMode;

    private long seq = 0;
    private long eventCount = 0;
    private boolean terminal = false;

    private final LinkedHashMap<String, Stage> stages = new LinkedHashMap<>();
    private final LinkedHashMap<Integer, List<long[]>> candidateStaging = new LinkedHashMap<>();
    private long totalBeamCandidates = 0;
    private long twoOutputHitCount = 0;
    private final List<Map<String, Object>> worldSeeds = new ArrayList<>();

    private long collectionStartMonoNs = 0;
    private long collectionStartEpochMs = 0;
    private String collectionStartUtc = null;
    private int chunksScanned = 0;
    private int entries = 0;
    private int targetChunks = 1089;
    private int requestedChunks = 0;
    private int renderDistance = -1;
    private long lastProgressMonoNs = 0;
    private int lastProgressChunks = 0;

    // Context from the last kernel_start, used to enrich the numeric kernel_stats record.
    private long kernelBlocksPerType = 0;
    private long kernelXb0 = 0;
    private long kernelRuntimeConstMask = 0;
    private int kernelKind = 0; // 0 = unknown, 1 = vm-skip, 2 = k-skip

    private ScheduledFuture<?> timeoutFuture;
    private long timeoutDeadlineMonoNs = 0;
    private static ScheduledExecutorService timer;

    private static final class Stage {
        final String name;
        final long startMonoNs;
        final String startUtc;
        long endMonoNs;
        String endUtc;
        boolean ended;
        Map<String, Object> startExtra;
        Map<String, Object> endExtra;

        Stage(String name, long startMonoNs, String startUtc) {
            this.name = name;
            this.startMonoNs = startMonoNs;
            this.startUtc = startUtc;
        }
    }

    private PerfTrace(long startMonoNs, String startUtc) {
        this.startMonoNs = startMonoNs;
        this.startUtc = startUtc;
        this.startEpochMs = Instant.parse(startUtc).toEpochMilli();
        this.runId = RUN_ID_FMT.format(Instant.parse(startUtc)) + "-" + ProcessHandle.current().pid();
        this.modVersion = RuntimeConfig.modVersion();
        this.minecraftVersion = "26.4";
        this.kernelRequested = RuntimeConfig.kernel();
        this.beamMode = RuntimeConfig.beam();
        this.earlyStop = RuntimeConfig.earlyStop();
        this.threads = RuntimeConfig.threads();
        this.mode = RuntimeConfig.mode();
        this.timeoutSeconds = RuntimeConfig.timeoutSeconds();
        this.milestone = RuntimeConfig.milestone();
        this.candidateMode = RuntimeConfig.candidateMode();
    }

    /**
     * Initialise the trace. Must be called once, after {@link BedrockSeed#LOGGER} exists
     * (the mod does this at the top of its static initialiser, before loading the native
     * library) and before any other PerfTrace method that emits.
     */
    public static synchronized void init() {
        if (I != null) {
            return;
        }
        long mono = System.nanoTime();
        PerfTrace t = new PerfTrace(mono, utcNow());
        I = t;
        t.emit("run_start",
            "run_id", t.runId,
            "mod_id", BedrockSeed.MOD_ID,
            "mod_version", t.modVersion,
            "minecraft_version", t.minecraftVersion,
            "kernel_requested", t.kernelRequested,
            "beam_mode", t.beamMode,
            "early_stop", t.earlyStop,
            "threads", t.threads,
            "mode", t.mode,
            "timeout_seconds", t.timeoutSeconds,
            "milestone", t.milestone,
            "candidate_mode", t.candidateMode,
            "java_version", System.getProperty("java.version"),
            "os_name", System.getProperty("os.name"),
            "os_arch", System.getProperty("os.arch"),
            "available_processors", Runtime.getRuntime().availableProcessors());
    }

    public static synchronized boolean initialized() {
        return I != null;
    }

    public static synchronized String runId() {
        return I == null ? "uninitialized" : I.runId;
    }

    public static synchronized boolean isTerminal() {
        return I == null || I.terminal;
    }

    public static synchronized boolean hasWorldSeed() {
        return I != null && !I.worldSeeds.isEmpty();
    }

    public static synchronized String firstWorldSeedDecimal() {
        if (I == null || I.worldSeeds.isEmpty()) {
            return null;
        }
        return String.valueOf(I.worldSeeds.get(0).get("world_seed"));
    }

    // ------------------------------------------------------------------ event plumbing

    private static String utcNow() {
        return Instant.now().truncatedTo(ChronoUnit.MILLIS).toString();
    }

    private static double round3(double v) {
        return Math.round(v * 1000.0) / 1000.0;
    }

    private static double msBetween(long fromMonoNs, long toMonoNs) {
        return round3((toMonoNs - fromMonoNs) / 1_000_000.0);
    }

    private static String hex16(long v) {
        return String.format(Locale.ROOT, "%016x", v);
    }

    private static String hex10(long v) {
        return String.format(Locale.ROOT, "%010x", v & 0xFFFFFFFFFFL);
    }

    private static LinkedHashMap<String, Object> fields(Object... kv) {
        LinkedHashMap<String, Object> m = new LinkedHashMap<>();
        for (int i = 0; i + 1 < kv.length; i += 2) {
            m.put(String.valueOf(kv[i]), kv[i + 1]);
        }
        return m;
    }

    private LinkedHashMap<String, Object> makeEvent(String name, Map<String, Object> extra) {
        long mono = System.nanoTime();
        LinkedHashMap<String, Object> m = new LinkedHashMap<>();
        m.put("event", name);
        m.put("seq", seq++);
        m.put("ts_utc", utcNow());
        m.put("mono_ns", mono);
        m.put("elapsed_ms", round3((mono - startMonoNs) / 1_000_000.0));
        if (extra != null) {
            for (Map.Entry<String, Object> e : extra.entrySet()) {
                if (!m.containsKey(e.getKey())) {
                    m.put(e.getKey(), e.getValue());
                }
            }
        }
        return m;
    }

    /** Single telemetry channel: the existing mod logger (Minecraft console + logs/latest.log). */
    private static void logLine(String line) {
        BedrockSeed.LOGGER.info(line);
    }

    private void writeEvent(LinkedHashMap<String, Object> m) {
        eventCount++;
        logLine(PREFIX + toJson(m));
    }

    private void emit(String name, Object... kv) {
        writeEvent(makeEvent(name, fields(kv)));
    }

    private void emitMap(String name, LinkedHashMap<String, Object> kv) {
        writeEvent(makeEvent(name, kv));
    }

    public static synchronized void event(String name, Object... kv) {
        if (I != null) {
            I.emit(name, kv);
        }
    }

    // ------------------------------------------------------------------ stages

    public static synchronized void stageStart(String stage, String eventName, Object... kv) {
        if (I == null) {
            return;
        }
        long mono = System.nanoTime();
        String utc = utcNow();
        Stage s = I.stages.get(stage);
        if (s == null || s.ended) {
            s = new Stage(stage, mono, utc);
            I.stages.put(stage, s);
        }
        s.startExtra = fields(kv);
        LinkedHashMap<String, Object> m = new LinkedHashMap<>();
        m.put("stage", stage);
        m.putAll(fields(kv));
        I.emitMap(eventName, m);
    }

    public static synchronized void stageEnd(String stage, String eventName, Object... kv) {
        if (I == null) {
            return;
        }
        long mono = System.nanoTime();
        String utc = utcNow();
        Stage s = I.stages.get(stage);
        if (s == null) {
            // Defensive: end without a matching start (should not happen).
            s = new Stage(stage, mono, utc);
            I.stages.put(stage, s);
        }
        s.endMonoNs = mono;
        s.endUtc = utc;
        s.ended = true;
        s.endExtra = fields(kv);
        LinkedHashMap<String, Object> m = new LinkedHashMap<>();
        m.put("stage", stage);
        m.put("duration_ms", msBetween(s.startMonoNs, mono));
        m.put("duration_ns", mono - s.startMonoNs);
        m.putAll(fields(kv));
        I.emitMap(eventName, m);
    }

    // ------------------------------------------------------------------ lifecycle hooks

    /** Log the client join. Does not depend on Minecraft classes (values pre-formatted by caller). */
    public static synchronized void onJoin(String playerName, double x, double y, double z,
                                           String dimension, int renderDistance) {
        if (I == null) {
            return;
        }
        I.emit("join",
            "player", playerName,
            "x", round3(x),
            "y", round3(y),
            "z", round3(z),
            "dimension", dimension,
            "render_distance", renderDistance);
        I.armTimeoutLocked("join");
    }

    public static synchronized void collectionStart(int cx, int cy, int cz, int renderDistance) {
        if (I == null) {
            return;
        }
        if (I.collectionStartMonoNs == 0) {
            I.collectionStartMonoNs = System.nanoTime();
            I.collectionStartEpochMs = Instant.now().toEpochMilli();
            I.collectionStartUtc = utcNow();
        }
        I.renderDistance = renderDistance;
        I.requestedChunks = (2 * renderDistance + 1) * (2 * renderDistance + 1);
        I.targetChunks = BlockDataManager.TARGET_CHUNKS;
        I.chunksScanned = 0;
        I.entries = 0;
        I.lastProgressMonoNs = I.collectionStartMonoNs;
        I.lastProgressChunks = 0;
        LinkedHashMap<String, Object> m = new LinkedHashMap<>();
        m.put("stage", "collection");
        m.put("center_x", cx);
        m.put("center_y", cy);
        m.put("center_z", cz);
        m.put("render_distance", renderDistance);
        m.put("requested_chunks", I.requestedChunks);
        m.put("target_chunks", I.targetChunks);
        m.put("render_distance_sufficient", I.requestedChunks >= I.targetChunks);
        I.stages.put("collection", new Stage("collection", I.collectionStartMonoNs, I.collectionStartUtc));
        I.stages.get("collection").startExtra = new LinkedHashMap<>(m);
        I.emitMap("collection_start", m);
        I.armTimeoutLocked("collection");
    }

    /** Called after every completed chunk scan (on the cracking executor thread). */
    public static synchronized void onChunkScanned(int chunks, int target, int totalEntries) {
        if (I == null || I.collectionStartMonoNs == 0) {
            return;
        }
        I.chunksScanned = chunks;
        I.entries = totalEntries;
        I.targetChunks = target;
        boolean milestone = chunks == 1 || chunks == target
            || (I.milestone > 0 && chunks % I.milestone == 0);
        if (milestone) {
            long now = System.nanoTime();
            long dtNs = now - I.lastProgressMonoNs;
            int dc = chunks - I.lastProgressChunks;
            double cps = dtNs > 0 ? dc / (dtNs / 1e9) : 0.0;
            I.emit("collection_progress",
                "chunks", chunks,
                "target_chunks", target,
                "entries", totalEntries,
                "percent", round3(100.0 * chunks / target),
                "chunks_per_s", round3(cps),
                "eta_ms", cps > 0 ? round3((target - chunks) / cps * 1000.0) : null,
                "interval_chunks", dc,
                "interval_ms", msBetween(I.lastProgressMonoNs, now));
            I.lastProgressMonoNs = now;
            I.lastProgressChunks = chunks;
        }
    }

    public static synchronized void collectionComplete(int chunks, int totalEntries) {
        if (I == null) {
            return;
        }
        I.chunksScanned = chunks;
        I.entries = totalEntries;
        Stage s = I.stages.get("collection");
        if (s != null && s.ended) {
            return;
        }
        // End the collection stage but use its own event name.
        stageEnd("collection", "collection_complete",
            "chunks", chunks, "target_chunks", I.targetChunks, "entries", totalEntries);
    }

    // ------------------------------------------------------------------ native callbacks

    /** Beam candidate stream from blocks.cpp::perfLogCandidates (already on the Java thread). */
    private void onBeamCandidate(int search, long maskLo, long maskHi, long w0, long w1, long index) {
        totalBeamCandidates++;
        if ("off".equals(candidateMode)) {
            return;
        }
        if ("full".equals(candidateMode)) {
            LinkedHashMap<String, Object> m = fields(
                "kind", "beam_candidate",
                "search", search,
                "mask_lo", "0x" + hex16(maskLo),
                "mask_hi", "0x" + hex16(maskHi),
                "w0", "0x" + hex16(w0),
                "w1", "0x" + hex16(w1),
                "index", index);
            emitMap("candidate_found", m);
            return;
        }
        // Default "bulk": stage 5 longs per candidate and emit ONE compressed record per search.
        candidateStaging.computeIfAbsent(search, k -> new ArrayList<>())
            .add(new long[]{maskLo, maskHi, w0, w1, index});
    }

    /** One beam_candidates record per search: hex128 concat of w0,w1 in index order. */
    private void flushBulkCandidates(int search) {
        List<long[]> list = candidateStaging.remove(search);
        if (list == null || list.isEmpty()) {
            return;
        }
        StringBuilder hex = new StringBuilder(list.size() * 32);
        for (long[] c : list) {
            hex.append(hex16(c[2])).append(hex16(c[3]));
        }
        long[] first = list.get(0);
        long[] last = list.get(list.size() - 1);
        LinkedHashMap<String, Object> m = fields(
            "kind", "beam_candidates_bulk",
            "search", search,
            "count", list.size(),
            "mask_lo", "0x" + hex16(first[0]),
            "mask_hi", "0x" + hex16(first[1]),
            "encoding", "hex128_concat_w0_w1_in_index_order",
            "w0w1_hex", hex.toString(),
            "first_index", first[4],
            "last_index", last[4]);
        emitMap("beam_candidates", m);
    }

    private void flushAllStagedCandidates() {
        if (candidateStaging.isEmpty()) {
            return;
        }
        for (Integer search : new ArrayList<>(candidateStaging.keySet())) {
            flushBulkCandidates(search);
        }
    }

    /**
     * Called from JNI (BlockDataManager.nativePerfEvent). Maps raw native telemetry to
     * named JSON events. Any unknown event is still logged verbatim with six integer slots.
     * All numeric kernel statistics come through this bridge; the native side prints no
     * stdout telemetry unless compiled with BEDROCKSEED_NATIVE_DEBUG.
     */
    public static synchronized void nativeEvent(String event, long a, long b, long c, long d, long e, long f) {
        if (I == null) {
            return;
        }
        switch (event) {
            case "bit_search_start" -> stageStart("bitSearch" + a, "bit_search_start", "search", (int) a);
            case "bit_search_end" -> {
                I.flushBulkCandidates((int) a);
                stageEnd("bitSearch" + a, "bit_search_end",
                    "search", (int) a, "candidates", (int) b);
            }
            case "cnf_build_start" -> stageStart("cnfBuild", "cnf_build_start");
            case "cnf_build_end" -> stageEnd("cnfBuild", "cnf_build_end", "vars", (int) a);
            case "kissat_start" -> stageStart("kissat", "kissat_start");
            case "kissat_end" -> stageEnd("kissat", "kissat_end", "result", (int) a);
            case "sat_model_found" -> event("sat_model_found",
                "out1_hex", hex16(a), "out2_hex", hex16(b));
            case "crackfp_start" -> stageStart("crackFP", "crackfp_start",
                "out1_hex", hex16(a), "out2_hex", hex16(b), "kernel_requested", RuntimeConfig.kernel());
            case "crackfp_end" -> stageEnd("crackFP", "crackfp_end");
            case "xvs_ready" -> event("xvs_ready",
                "xvs1", a, "xvs2", b, "xvs3", c, "xvs4", d, "xvs5", e);
            case "beam_score_start" -> event("beam_score_start", "search", (int) a, "mode", (int) b);
            case "beam_score_end" -> event("beam_score_end", "search", (int) a, "candidates", (int) b);
            case "candidate" -> I.onBeamCandidate((int) a, b, c, d, e, f);
            case "two_output_hit", "two_output_hit_opt" -> {
                boolean opt = event.endsWith("_opt");
                String source = opt ? effectiveKernelOrOpt() : "baseline";
                LinkedHashMap<String, Object> m = fields(
                    "kind", "two_output_hit",
                    "source", source,
                    "lo_hex", "0x" + hex16(a),
                    "hi_hex", "0x" + hex16(b),
                    "guess_hex", "0x" + hex10(c),
                    "ordinal", d,
                    "canonical", opt && f != 0);
                I.twoOutputHitCount++;
                I.emitMap("candidate_found", m);
            }
            case "world_seed" -> {
                long seed = a;
                boolean opt = e != 0;
                String source = opt ? effectiveKernelOrOpt() : "baseline";
                LinkedHashMap<String, Object> m = fields(
                    "world_seed", Long.toUnsignedString(seed),
                    "world_seed_hex", "0x" + hex16(seed),
                    "lo_hex", "0x" + hex16(b),
                    "hi_hex", "0x" + hex16(c),
                    "guess_hex", "0x" + hex10(d),
                    "source", source);
                I.worldSeeds.add(new LinkedHashMap<>(m));
                I.emitMap("world_seed_found", m);
            }
            case "kernel_start" -> {
                I.kernelBlocksPerType = a;
                I.kernelXb0 = b;
                I.kernelRuntimeConstMask = c;
                I.kernelKind = f == 2 ? 2 : 1;
                event("kernel_start",
                    "kernel", f == 2 ? "k-skip-lmask-table" : "vm-skip-lmask-table",
                    "blocks_per_type", a, "xb0", b, "runtime_const_mask", c,
                    "early_stop", d != 0, "threads", e);
            }
            case "kernel_stats" -> {
                // Raw numbers carried by the existing 6-slot bridge (no JNI signature change):
                //   a=counted_batches b=planned_batches c=filter_passes d=events
                //   e=scan_microseconds f=coverage_complete
                // Derived exactly as the native *_SKIP_STATS line did; kernel_start supplies
                // blocks_per_type/xb0/runtime_const_mask. Both K and VM are wide covers (NT=64).
                long candidatesPlanned = b * KERNEL_SIMD_LANES;
                long candidatesProcessed = a * KERNEL_SIMD_LANES;
                double cps = e > 0 ? candidatesProcessed / (e / 1_000_000.0) : 0.0;
                boolean coverageComplete = f != 0;
                boolean fullCover = I.kernelKind != 0 && I.kernelBlocksPerType == KERNEL_FULL_BLOCKS
                    && I.kernelXb0 == 0;
                event("kernel_stats",
                    "counted_batches", a, "planned_batches", b, "filter_passes", c,
                    "events", d, "scan_ms", round3(e / 1000.0), "coverage_complete", coverageComplete,
                    "units", I.kernelBlocksPerType * KERNEL_UNITS_PER_BLOCK,
                    "blocks_per_type", I.kernelBlocksPerType, "xb0", I.kernelXb0,
                    "runtime_const_mask", I.kernelRuntimeConstMask,
                    "candidates_planned", candidatesPlanned,
                    "candidates_processed", candidatesProcessed,
                    "candidates_per_second", round3(cps),
                    "full_cover", fullCover,
                    "full_cover_complete", fullCover && coverageComplete);
            }
            case "kernel_end" -> event("kernel_end", "rc", a, "out1_hex", hex16(b), "out2_hex", hex16(c));
            case "kernel_selected" -> {
                String eff = a == 1
                    ? (b == 1 ? "k-skip-lmask-table" : "vm-skip-lmask-table")
                    : "baseline";
                RuntimeConfig.setEffectiveKernel(eff);
                event("kernel_selected",
                    "kernel", eff,
                    "selected_optimized", a == 1,
                    "requested_mode", b == 1 ? "k" : (b == 2 ? "vm" : "baseline"),
                    "early_stop", c != 0,
                    "threads", d,
                    "requested_optimized", b != 0);
            }
            case "pipeline_aborted" -> event("pipeline_aborted", "code", a);
            case "native_crack_start" -> event("native_crack_start", "entries", a, "mode", b);
            default -> event(event, "a", a, "b", b, "c", c, "d", d, "e", e, "f", f);
        }
    }

    // ------------------------------------------------------------------ timeout

    private void armTimeoutLocked(String phase) {
        if (timeoutSeconds <= 0 || terminal || !RuntimeConfig.autostart()) {
            return;
        }
        long deadline = System.nanoTime() + timeoutSeconds * 1_000_000_000L;
        timeoutDeadlineMonoNs = deadline;
        if (timeoutFuture != null) {
            timeoutFuture.cancel(false);
        }
        synchronized (PerfTrace.class) {
            if (timer == null) {
                timer = Executors.newSingleThreadScheduledExecutor(
                    Thread.ofPlatform().daemon().name("BedrockSeed timeout").factory());
            }
        }
        timeoutFuture = timer.schedule(() -> onTimeout(phase), timeoutSeconds, TimeUnit.SECONDS);
        emit("timeout_armed", "phase", phase,
            "timer_anchor", "collection".equals(phase) ? "collection_start" : "join",
            "timeout_seconds", timeoutSeconds);
    }

    private static void onTimeout(String phase) {
        boolean finished;
        synchronized (PerfTrace.class) {
            if (I == null || I.terminal) {
                return;
            }
            // phase is the arm label ("collection" or "join"), NOT the currently executing stage.
            String anchor = "collection".equals(phase) ? "collection_start" : "join";
            I.emit("timeout_expired", "phase", phase, "timer_anchor", anchor,
                "timeout_seconds", I.timeoutSeconds);
            finished = I.doFinish("timeout", 2, "timeout_after_" + anchor);
        }
        if (finished && RuntimeConfig.autoExit()) {
            AutoExit.terminate(2);
        }
    }

    // ------------------------------------------------------------------ finish / summary

    /**
     * Records a terminal outcome once. Returns true if this call performed the finalisation
     * (subsequent calls, e.g. from a late-returning native call after timeout, return false).
     */
    public static synchronized boolean finish(String status, int exitCode, String reason, Object... extra) {
        if (I == null) {
            return false;
        }
        return I.doFinish(status, exitCode, reason, extra);
    }

    private boolean doFinish(String status, int exitCode, String reason, Object... extra) {
        if (terminal) {
            return false;
        }
        flushAllStagedCandidates();
        terminal = true;
        long endMono = System.nanoTime();
        String endUtc = utcNow();
        if (timeoutFuture != null) {
            timeoutFuture.cancel(false);
            timeoutFuture = null;
        }

        // Close the total clock stage from collection start to terminal outcome.
        if (collectionStartMonoNs > 0) {
            Stage total = new Stage("total_collection_to_finish", collectionStartMonoNs, collectionStartUtc);
            total.endMonoNs = endMono;
            total.endUtc = endUtc;
            total.ended = true;
            stages.put(total.name, total);
        }
        Stage runStage = new Stage("run_total", startMonoNs, startUtc);
        runStage.endMonoNs = endMono;
        runStage.endUtc = endUtc;
        runStage.ended = true;
        stages.put(runStage.name, runStage);

        String termEvent = switch (status) {
            case "success" -> "run_complete";
            case "timeout" -> "run_timeout";
            default -> "run_failed";
        };
        LinkedHashMap<String, Object> term = new LinkedHashMap<>();
        term.put("status", status);
        term.put("exit_code", exitCode);
        if (reason != null) {
            term.put("reason", reason);
        }
        String ws = firstWorldSeedDecimal();
        term.put("world_seed", ws == null ? "none" : ws);
        term.put("world_seed_hex", ws == null ? "none" : worldSeedHex(ws));
        term.put("chunks_scanned", chunksScanned);
        term.put("entries", entries);
        term.put("collection_to_finish_ms", collectionStartMonoNs > 0 ? msBetween(collectionStartMonoNs, endMono) : null);
        term.put("duration_ms_total", msBetween(startMonoNs, endMono));
        for (int i = 0; i + 1 < extra.length; i += 2) {
            term.put(String.valueOf(extra[i]), extra[i + 1]);
        }
        writeEvent(makeEvent(termEvent, term));

        LinkedHashMap<String, Object> summary = buildSummary(status, exitCode, reason, endUtc, endMono, extra);
        logLine(SUMMARY_PREFIX + toJson(summary));
        return true;
    }

    private static String worldSeedHex(String dec) {
        try {
            return "0x" + String.format(Locale.ROOT, "%016x", Long.parseUnsignedLong(dec));
        } catch (NumberFormatException e) {
            return "none";
        }
    }

    private static String effectiveKernelOrOpt() {
        String k = RuntimeConfig.effectiveKernel();
        return (k == null || k.equals("unknown")) ? "optimized" : k;
    }

    private LinkedHashMap<String, Object> buildSummary(String status, int exitCode, String reason,
                                                       String endUtc, long endMono, Object... extra) {
        LinkedHashMap<String, Object> s = new LinkedHashMap<>();
        s.put("schema_version", SCHEMA_VERSION);
        s.put("run_id", runId);
        s.put("status", status);
        s.put("exit_code", exitCode);
        s.put("reason", reason);
        s.put("mod_id", BedrockSeed.MOD_ID);
        s.put("mod_version", modVersion);
        s.put("minecraft_version", minecraftVersion);
        s.put("kernel_requested", kernelRequested);
        s.put("kernel_effective", RuntimeConfig.effectiveKernel());
        s.put("beam_mode", beamMode);
        s.put("early_stop", earlyStop);
        s.put("early_stop_effective", earlyStop && "vm".equals(kernelRequested));
        s.put("threads", threads);
        s.put("mode", mode);
        s.put("timeout_seconds", timeoutSeconds);
        s.put("milestone", milestone);
        s.put("candidate_mode", candidateMode);
        s.put("started_utc", startUtc);
        s.put("finished_utc", endUtc);
        s.put("started_epoch_ms", startEpochMs);
        s.put("finished_epoch_ms", Instant.parse(endUtc).toEpochMilli());
        s.put("duration_ms_total", msBetween(startMonoNs, endMono));
        s.put("collection_start_utc", collectionStartUtc);
        s.put("collection_to_finish_ms", collectionStartMonoNs > 0 ? msBetween(collectionStartMonoNs, endMono) : null);
        s.put("chunks_scanned", chunksScanned);
        s.put("target_chunks", targetChunks);
        s.put("requested_chunks", requestedChunks);
        s.put("render_distance", renderDistance);
        s.put("entries", entries);
        s.put("beam_candidate_count", totalBeamCandidates);
        s.put("two_output_hit_count", twoOutputHitCount);
        s.put("world_seed_event_count", worldSeeds.size());
        String ws = firstWorldSeedDecimal();
        s.put("world_seed", ws == null ? "none" : ws);
        s.put("world_seed_hex", ws == null ? "none" : worldSeedHex(ws));
        List<Map<String, Object>> sl = new ArrayList<>();
        for (Stage st : stages.values()) {
            LinkedHashMap<String, Object> m = new LinkedHashMap<>();
            m.put("name", st.name);
            if (st.ended) {
                m.put("duration_ms", msBetween(st.startMonoNs, st.endMonoNs));
                m.put("open", false);
            } else {
                m.put("open", true);
            }
            sl.add(m);
        }
        s.put("stages", sl);
        s.put("event_count", eventCount);
        s.put("extra", fields(extra));
        return s;
    }

    // ------------------------------------------------------------------ minimal JSON writer

    public static String toJson(Object o) {
        StringBuilder sb = new StringBuilder(256);
        writeJson(o, sb);
        return sb.toString();
    }

    private static void writeJson(Object o, StringBuilder sb) {
        if (o == null) {
            sb.append("null");
        } else if (o instanceof String s) {
            sb.append('"');
            escapeJson(s, sb);
            sb.append('"');
        } else if (o instanceof Boolean || o instanceof Integer || o instanceof Long || o instanceof Short || o instanceof Byte) {
            sb.append(o);
        } else if (o instanceof Double d) {
            if (Double.isFinite(d)) {
                sb.append(d);
            } else {
                sb.append("null");
            }
        } else if (o instanceof Float f) {
            if (Float.isFinite(f)) {
                sb.append(f);
            } else {
                sb.append("null");
            }
        } else if (o instanceof Map<?, ?> m) {
            sb.append('{');
            boolean first = true;
            for (Map.Entry<?, ?> e : m.entrySet()) {
                if (!first) {
                    sb.append(',');
                }
                first = false;
                sb.append('"');
                escapeJson(String.valueOf(e.getKey()), sb);
                sb.append("\":");
                writeJson(e.getValue(), sb);
            }
            sb.append('}');
        } else if (o instanceof Iterable<?> it) {
            sb.append('[');
            boolean first = true;
            for (Object v : it) {
                if (!first) {
                    sb.append(',');
                }
                first = false;
                writeJson(v, sb);
            }
            sb.append(']');
        } else {
            sb.append('"');
            escapeJson(String.valueOf(o), sb);
            sb.append('"');
        }
    }

    private static void escapeJson(String s, StringBuilder sb) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"' -> sb.append("\\\"");
                case '\\' -> sb.append("\\\\");
                case '\n' -> sb.append("\\n");
                case '\r' -> sb.append("\\r");
                case '\t' -> sb.append("\\t");
                case '\b' -> sb.append("\\b");
                case '\f' -> sb.append("\\f");
                default -> {
                    if (c < 0x20) {
                        sb.append(String.format(Locale.ROOT, "\\u%04x", (int) c));
                    } else {
                        sb.append(c);
                    }
                }
            }
        }
    }
}
