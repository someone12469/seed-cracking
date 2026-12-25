package bedrock;

import bedrock.generated.BedrockNative;
import bedrock.generated.block_entry;
import com.google.common.collect.ImmutableMap;
import it.unimi.dsi.fastutil.longs.LongOpenHashSet;
import it.unimi.dsi.fastutil.longs.LongSet;
import it.unimi.dsi.fastutil.longs.LongSets;
import it.unimi.dsi.fastutil.objects.ObjectArrayList;
import it.unimi.dsi.fastutil.objects.ObjectList;
import it.unimi.dsi.fastutil.objects.ObjectLists;
import net.fabricmc.fabric.api.client.event.lifecycle.v1.ClientChunkEvents;
import net.minecraft.client.Minecraft;
import net.minecraft.core.BlockPos;
import net.minecraft.network.chat.ClickEvent;
import net.minecraft.network.chat.Component;
import net.minecraft.network.chat.HoverEvent;
import net.minecraft.network.chat.MutableComponent;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.chunk.ChunkAccess;
import net.minecraft.world.level.chunk.status.ChunkStatus;

import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.util.Arrays;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

public final class BlockDataManager {
    private BlockDataManager() {
    }

    private static final Minecraft minecraft = Minecraft.getInstance();

    private static final ExecutorService crackingExecutor = Executors.newSingleThreadExecutor(Thread.ofPlatform().daemon().name("BedrockSeed executor").factory());

    private static final Map<Block, Integer> STATES = ImmutableMap.<Block, Integer>builder()
        .put(Blocks.BEDROCK, BedrockNative.BEDROCK())
        .put(Blocks.RAW_IRON_BLOCK, BedrockNative.RAW())
        .put(Blocks.RAW_COPPER_BLOCK, BedrockNative.RAW())
        .put(Blocks.DEEPSLATE_IRON_ORE, BedrockNative.ORE())
        .put(Blocks.COPPER_ORE, BedrockNative.ORE())
        .put(Blocks.TUFF, BedrockNative.FILL())
        .put(Blocks.GRANITE, BedrockNative.FILL())
        .build();

    private static final Map<Block, Integer> STATES_FULL = ImmutableMap.<Block, Integer>builder()
        .putAll(STATES)
        .put(Blocks.STONE, BedrockNative.STONE())
        .put(Blocks.DEEPSLATE, BedrockNative.DEEPSLATE())
        .build();

    public static final int TARGET_CHUNKS = (2 * 16 + 1) * (2 * 16 + 1);

    private static volatile boolean collecting = false;
    private static final LongSet scannedChunks = LongSets.synchronize(new LongOpenHashSet());
    private static final ObjectList<BlockData> data = ObjectLists.synchronize(new ObjectArrayList<>());

    public static void scanChunk(ChunkPos pos) {
        if (!collecting || scannedChunks.contains(pos.pack())) {
            return;
        }
        crackingExecutor.submit(() -> {
            if (!collecting) {
                return;
            }
            ChunkAccess chunk = minecraft.level.getChunk(pos.x(), pos.z(), ChunkStatus.FULL, false);
            if (chunk == null) {
                return;
            }
            int minX = pos.getMinBlockX();
            int minZ = pos.getMinBlockZ();
            for (int x = 0; x < 16; x++) {
                for (int z = 0; z < 16; z++) {
                    for (int y = -63; y <= 50; y++) {
                        BlockPos bpos = new BlockPos(minX + x, y, minZ + z);
                        Block b = chunk.getBlockState(bpos).getBlock();
                        if (STATES.containsKey(b) || (y >= 1 && y <= 7 && STATES_FULL.containsKey(b))) {
                            data.add(new BlockData(bpos, STATES_FULL.get(b)));
                        }
                    }
                }
            }
            onChunkScanned(pos);
        });
    }

    private static void startCracking() {
        int size = data.size();
        int scanned = scannedChunks.size();
        PerfTrace.collectionComplete(scanned, size);
        BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.startedCracking", size));
        PerfTrace.stageStart("startCracking", "start_cracking",
            "entries", size, "mode", RuntimeConfig.mode(),
            "kernel_requested", RuntimeConfig.kernel(),
            "threads", RuntimeConfig.threads());

        boolean success = false;
        String error = null;

        try (Arena arena = Arena.ofConfined()) {
            MemorySegment entries = block_entry.allocateArray(size, arena);
            for (int i = 0; i < size; i++) {
                BlockData blockData = data.get(i);
                MemorySegment entry = block_entry.asSlice(entries, i);
                block_entry.x(entry, blockData.pos.getX());
                block_entry.y(entry, blockData.pos.getY());
                block_entry.z(entry, blockData.pos.getZ());
                block_entry.typ(entry, blockData.typ);
            }

            stopCollecting();

            int kernelCode = switch (RuntimeConfig.kernel()) {
                case "baseline" -> 0;
                case "vm" -> 2;
                default -> 1;
            };
            boolean beamFast = "fast".equals(RuntimeConfig.beam());
            nativeSetKernel(kernelCode, RuntimeConfig.threads(), RuntimeConfig.earlyStop() ? 1 : 0, beamFast ? 1 : 0);
            if (kernelCode == 1 && RuntimeConfig.earlyStop()) {
                PerfTrace.event("early_stop_ignored",
                    "reason", "static K cover has no early-stop path; running exhaustive scan");
            }
            PerfTrace.event("native_call_begin",
                "kernel_requested", RuntimeConfig.kernel(),
                "threads", RuntimeConfig.threads(),
                "early_stop", RuntimeConfig.earlyStop(),
                "beam", RuntimeConfig.beam(),
                "mode", RuntimeConfig.mode(),
                "entries", size);

            BedrockNative.bedrockseed$crack(size, entries, RuntimeConfig.mode());
            PerfTrace.event("native_call_end");
            BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.finishedCracking"));
            success = PerfTrace.hasWorldSeed();
            if (!success) {
                error = "native_returned_without_world_seed";
            }
        } catch (Throwable t) {
            error = "exception: " + t;
            BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.unknownError"));
            BedrockSeed.LOGGER.error("An unknown error occurred", t);
            PerfTrace.event("pipeline_error", "error", t.toString());
        } finally {
            PerfTrace.stageEnd("startCracking", "start_cracking_end",
                "success", success, "error", error == null ? "none" : error);
        }

        boolean fin;
        if (success) {
            fin = PerfTrace.finish("success", 0, null);
        } else {
            fin = PerfTrace.finish("failed", 3, error);
        }
        if (fin) {
            AutoExit.terminate(success ? 0 : 3);
        }
    }

    public static void startCollecting() {
        collecting = true;
    }

    public static boolean isCollecting() {
        return collecting;
    }

    public static int getScannedChunks() {
        return scannedChunks.size();
    }

    public static void stopCollecting() {
        collecting = false;

        scannedChunks.clear();
        data.clear();
    }

    private static void onChunkScanned(ChunkPos pos) {
        scannedChunks.add(pos.pack());
        int count = scannedChunks.size();
        PerfTrace.onChunkScanned(count, TARGET_CHUNKS, data.size());

        if (count >= TARGET_CHUNKS) {
            startCracking();
        }
    }

    public static void registerEvents() {
        ClientChunkEvents.CHUNK_LOAD.register((_, chunk) -> scanChunk(chunk.getPos()));
    }

    public record BlockData(BlockPos pos, int typ) {
    }

    /** JNI hook: copies the selected kernel/scoring configuration into the native side. */
    public static native void nativeSetKernel(int kernel, int threads, int earlyStop, int beamFast);

    /** JNI callback used by the native pipeline to emit structured perf events. */
    @SuppressWarnings("unused")
    public static void nativePerfEvent(String event, long a, long b, long c, long d, long e, long f) {
        PerfTrace.nativeEvent(event, a, b, c, d, e, f);
    }

    // Called through JNI
    @SuppressWarnings("unused")
    public static void sendUpdate(String update, boolean onlyLog, Object... args) {
        Object[] components = Arrays.stream(args)
            .map(arg -> {
                String string = String.valueOf(arg);
                return Component.literal(string).withStyle(s -> s
                    .withUnderlined(true)
                    .withHoverEvent(new HoverEvent.ShowText(Component.translatable("chat.copy.click")))
                    .withClickEvent(new ClickEvent.CopyToClipboard(string))
                );
            }).toArray(Component[]::new);
        MutableComponent component = Component.translatable(update, components);
        BedrockSeed.displayMessage(component, onlyLog);
    }
}
