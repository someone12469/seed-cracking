package bedrock.command;

import bedrock.BedrockSeed;
import bedrock.BlockDataManager;
import bedrock.PerfTrace;
import com.mojang.brigadier.Command;
import com.mojang.brigadier.CommandDispatcher;
import com.mojang.brigadier.exceptions.CommandSyntaxException;
import com.mojang.brigadier.exceptions.SimpleCommandExceptionType;
import net.fabricmc.fabric.api.client.command.v2.FabricClientCommandSource;
import net.minecraft.client.Minecraft;
import net.minecraft.client.player.LocalPlayer;
import net.minecraft.core.BlockPos;
import net.minecraft.network.chat.Component;
import net.minecraft.world.level.ChunkPos;

import static net.fabricmc.fabric.api.client.command.v2.ClientCommands.*;

public class BedrockCrackCommand {

    private static final SimpleCommandExceptionType ALREADY_STARTED_EXCEPTION = new SimpleCommandExceptionType(Component.translatable("commands.bedrockcrack.alreadyStarted"));
    private static final SimpleCommandExceptionType NOT_STARTED_EXCEPTION = new SimpleCommandExceptionType(Component.translatable("commands.bedrockcrack.notStarted"));

    public static void register(CommandDispatcher<FabricClientCommandSource> dispatcher) {
        dispatcher.register(literal("bedrockcrack")
            .then(literal("start")
                .executes(ctx -> start(ctx.getSource())))
            .then(literal("progress")
                .executes(ctx -> progress(ctx.getSource())))
            .then(literal("stop")
                .executes(ctx -> stop(ctx.getSource()))));
    }

    private static int start(FabricClientCommandSource source) throws CommandSyntaxException {
        if (BlockDataManager.isCollecting()) {
            throw ALREADY_STARTED_EXCEPTION.create();
        }

        BlockPos center = BlockPos.containing(source.getPosition());
        int renderDistance = source.getClient().options.renderDistance().get();
        startCollectionAt(center, renderDistance);
        return Command.SINGLE_SUCCESS;
    }

    /**
     * Shared body of the {@code /bedrockcrack start} command, also reachable from the
     * headless autostart path if client command dispatch is unavailable.
     */
    public static void startCollectionAt(BlockPos center, int renderDistance) {
        if (BlockDataManager.isCollecting()) {
            return;
        }
        BlockDataManager.startCollecting();
        PerfTrace.collectionStart(center.getX(), center.getY(), center.getZ(), renderDistance);
        BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.startedCollecting"));

        ChunkPos pos = ChunkPos.containing(center);
        ChunkPos.rangeClosed(pos, renderDistance).forEach(BlockDataManager::scanChunk);
    }

    /** Autostart fallback: starts the same collection path from the local player. */
    public static void startFromClient(Minecraft client) {
        if (BlockDataManager.isCollecting()) {
            return;
        }
        LocalPlayer player = client.player;
        BlockPos center = player != null ? player.blockPosition() : BlockPos.ZERO;
        int renderDistance = client.options.renderDistance().get();
        startCollectionAt(center, renderDistance);
    }

    private static int progress(FabricClientCommandSource source) throws CommandSyntaxException {
        if (!BlockDataManager.isCollecting()) {
            throw NOT_STARTED_EXCEPTION.create();
        }

        int scannedChunks = BlockDataManager.getScannedChunks();
        BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.progress", scannedChunks, BlockDataManager.TARGET_CHUNKS));
        return scannedChunks;
    }

    private static int stop(FabricClientCommandSource source) throws CommandSyntaxException {
        if (!BlockDataManager.isCollecting()) {
            throw NOT_STARTED_EXCEPTION.create();
        }

        BlockDataManager.stopCollecting();
        BedrockSeed.displayMessage(Component.translatable("commands.bedrockcrack.stoppedCollecting"));

        return Command.SINGLE_SUCCESS;
    }
}
