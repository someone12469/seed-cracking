package bedrock.gametest;

import bedrock.BedrockSeed;
import bedrock.BlockDataManager;
import net.fabricmc.fabric.api.client.gametest.v1.FabricClientGameTest;
import net.fabricmc.fabric.api.client.gametest.v1.context.ClientGameTestContext;
import net.fabricmc.fabric.api.client.gametest.v1.context.TestSingleplayerContext;
import net.fabricmc.fabric.api.client.message.v1.ClientReceiveMessageEvents;
import net.minecraft.SharedConstants;
import net.minecraft.client.gui.screens.worldselection.WorldCreationUiState;
import net.minecraft.core.Holder;
import net.minecraft.core.registries.Registries;
import net.minecraft.network.chat.Component;
import net.minecraft.network.chat.contents.TranslatableContents;
import net.minecraft.world.Difficulty;
import net.minecraft.world.level.ChunkPos;
import net.minecraft.world.level.chunk.status.ChunkStatus;
import net.minecraft.world.level.gamerules.GameRules;
import net.minecraft.world.level.levelgen.presets.WorldPreset;
import net.minecraft.world.level.levelgen.presets.WorldPresets;

import java.util.HashMap;
import java.util.Map;

@SuppressWarnings("UnstableApiUsage")
public class ClientGameTest implements FabricClientGameTest {

    private static final int VIEW_DISTANCE = 20;
    private static final String TRANSLATION_KEY_PREFIX = "commands.bedrockcrack.";

    private static Map<String, TranslatableContents> messages = null;

    static {
        ClientReceiveMessageEvents.GAME.register((message, overlay) -> {
            if (!overlay && messages != null) {
                recordMessage(message);
            }
        });
    }

    @Override
    public void runTest(ClientGameTestContext testContext) {
        // random seed
        long seed = System.nanoTime();
        BedrockSeed.LOGGER.info("Client gametest world seed: {}", seed);
        testContext.runOnClient(client -> {
            messages = new HashMap<>();
            client.options.renderDistance().set(VIEW_DISTANCE);
        });
        try (TestSingleplayerContext singleplayerContext = testContext.worldBuilder().adjustSettings(settings -> {
            Holder.Reference<WorldPreset> preset = settings.getSettings().worldgenLoadContext().lookupOrThrow(Registries.WORLD_PRESET).getOrThrow(WorldPresets.NORMAL);
            settings.setWorldType(new WorldCreationUiState.WorldTypeEntry(preset));
            settings.setSeed(Long.toString(seed));
            settings.setGenerateStructures(true);
            settings.setDifficulty(Difficulty.PEACEFUL);
            settings.getGameRules().set(GameRules.SPAWN_MOBS, false, null);
            settings.getGameRules().set(GameRules.ADVANCE_TIME, false, null);
            settings.getGameRules().set(GameRules.ADVANCE_WEATHER, false, null);
        }).create()) {
            singleplayerContext.getServer().waitFor(_ -> singleplayerContext.getConnection().getServerPlayer().connection.hasClientLoaded());

            testContext.waitTicks(2 * SharedConstants.TICKS_PER_SECOND);
            testContext.runOnClient(client -> client.player.setYRot(0));
            testContext.waitTicks(2 * SharedConstants.TICKS_PER_SECOND);
            testContext.runOnClient(client -> client.player.setYRot(90));
            testContext.waitTicks(2 * SharedConstants.TICKS_PER_SECOND);
            testContext.runOnClient(client -> client.player.setYRot(180));
            testContext.waitTicks(2 * SharedConstants.TICKS_PER_SECOND);
            testContext.runOnClient(client -> client.player.setYRot(270));

            testContext.waitFor(client -> ChunkPos.rangeClosed(client.player.chunkPosition(), VIEW_DISTANCE)
                .filter(pos -> client.level.getChunk(pos.x(), pos.z(), ChunkStatus.FULL, false) != null)
                .count() >= BlockDataManager.TARGET_CHUNKS, 60 * SharedConstants.TICKS_PER_SECOND);

            testContext.runOnClient(client -> client.player.connection.sendCommand("bedrockcrack start"));
            testContext.waitFor(_ -> messages.containsKey(TRANSLATION_KEY_PREFIX + "foundWorldSeed")
                || messages.containsKey(TRANSLATION_KEY_PREFIX + "finishedCracking")
                || messages.containsKey(TRANSLATION_KEY_PREFIX + "unknownError"), 10 * 60 * SharedConstants.TICKS_PER_SECOND);

            testContext.runOnClient(_ -> {
                if (messages.containsKey(TRANSLATION_KEY_PREFIX + "unknownError")) {
                    throw new AssertionError("Could not crack seed " + seed + ", see the log");
                }
                TranslatableContents result = messages.get(TRANSLATION_KEY_PREFIX + "foundWorldSeed");
                Object arg = result == null ? null : result.getArgs()[0];
                String actual = arg instanceof Component component ? component.getString() : String.valueOf(arg);
                long actualSeed = Long.parseLong(actual);
                if (actualSeed != seed) {
                    throw new AssertionError("Expected world seed " + seed + ", found " + actual);
                }
            });
        } finally {
            testContext.runOnClient(_ -> {
                messages = null;
                BlockDataManager.stopCollecting();
            });
        }
    }

    private static void recordMessage(Component message) {
        if (message.getContents() instanceof TranslatableContents contents && contents.getKey().startsWith(TRANSLATION_KEY_PREFIX)) {
            messages.put(contents.getKey(), contents);
        }
        message.getSiblings().forEach(ClientGameTest::recordMessage);
    }
}
