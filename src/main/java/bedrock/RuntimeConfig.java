package bedrock;

/**
 * Runtime configuration. System properties ({@code -Dbedrockseed.*}) take precedence over
 * environment variables ({@code BEDROCKSEED_*}), which take precedence over the defaults.
 */
public final class RuntimeConfig {
    private RuntimeConfig() {
    }

    public static final String MOD_VERSION = "1.2.1-perf.1";

    private static volatile String effectiveKernel = "unknown";

    private static String raw(String key, String env) {
        String v = System.getProperty("bedrockseed." + key);
        if (v != null && !v.isBlank()) {
            return v.trim();
        }
        v = System.getenv(env);
        if (v != null && !v.isBlank()) {
            return v.trim();
        }
        return null;
    }

    private static boolean parseBool(String v, boolean def) {
        if (v == null) {
            return def;
        }
        String s = v.trim().toLowerCase();
        return switch (s) {
            case "1", "true", "yes", "on" -> true;
            case "0", "false", "no", "off" -> false;
            default -> def;
        };
    }

    private static int parseInt(String v, int def) {
        if (v == null) {
            return def;
        }
        try {
            return Integer.parseInt(v.trim());
        } catch (NumberFormatException e) {
            return def;
        }
    }

    public static String modVersion() {
        return MOD_VERSION;
    }

    public static boolean autostart() {
        return parseBool(raw("autostart", "BEDROCKSEED_AUTOSTART"), false);
    }

    public static boolean autoExit() {
        String v = raw("autoexit", "BEDROCKSEED_AUTOEXIT");
        return parseBool(v, autostart());
    }

    public static int timeoutSeconds() {
        int v = parseInt(raw("timeoutseconds", "BEDROCKSEED_TIMEOUT_SECONDS"), 900);
        return Math.max(0, v);
    }

    public static int mode() {
        int v = parseInt(raw("mode", "BEDROCKSEED_MODE"), 31);
        return Math.min(31, Math.max(1, v));
    }

    /**
     * "k" (default; static K cover + lmask table, AVX-512F), "vm" (hybrid min(V,H_C), the
     * previous audited kernel; the only one with the optional early stop) or "baseline".
     */
    public static String kernel() {
        String s = raw("kernel", "BEDROCKSEED_KERNEL");
        if (s == null) {
            return "k";
        }
        return switch (s.trim().toLowerCase()) {
            case "baseline", "orig", "original", "none", "off", "legacy" -> "baseline";
            case "vm", "vm-skip", "vmskip", "vm-skip-lmask", "vm-skip-lmask-table" -> "vm";
            default -> "k";
        };
    }

    public static boolean earlyStop() {
        return parseBool(raw("earlystop", "BEDROCKSEED_EARLYSTOP"), false);
    }

    public static int threads() {
        int v = parseInt(raw("threads", "BEDROCKSEED_THREADS"), 0);
        if (v <= 0) {
            return Math.max(1, Runtime.getRuntime().availableProcessors());
        }
        return v;
    }

    public static int milestone() {
        int v = parseInt(raw("milestone", "BEDROCKSEED_MILESTONE"), 64);
        return Math.max(0, v);
    }

    /**
     * Beam candidate records: "bulk" (default; ONE compressed beam_candidates event per search,
     * hex128 concat of w0,w1), "full" (one candidate_found event per candidate, buffered and
     * console-silent) or "off" (no per-candidate records; counts only).
     */
    public static String candidateMode() {
        String s = raw("candidates", "BEDROCKSEED_CANDIDATES");
        if (s == null) {
            return "bulk";
        }
        return switch (s.trim().toLowerCase()) {
            case "full", "all", "events" -> "full";
            case "off", "none", "0" -> "off";
            default -> "bulk";
        };
    }

    /** "fast" (default; class-segmented AVX-512/AVX2 beam scorer) or "baseline" (legacy loop). */
    public static String beam() {
        String s = raw("beam", "BEDROCKSEED_BEAM");
        if (s == null) {
            return "fast";
        }
        return switch (s.trim().toLowerCase()) {
            case "baseline", "legacy", "scalar", "orig", "original", "off" -> "baseline";
            default -> "fast";
        };
    }

    public static String effectiveKernel() {
        return effectiveKernel;
    }

    public static void setEffectiveKernel(String k) {
        effectiveKernel = k;
    }
}
