package bedrock;

import bedrock.command.BedrockCrackCommand;
import bedrock.generated.BedrockNative;
import com.mojang.brigadier.CommandDispatcher;
import net.fabricmc.api.ClientModInitializer;
import net.fabricmc.fabric.api.client.command.v2.ClientCommandRegistrationCallback;
import net.fabricmc.fabric.api.client.command.v2.FabricClientCommandSource;
import net.fabricmc.fabric.api.client.networking.v1.ClientPlayConnectionEvents;
import net.fabricmc.loader.api.FabricLoader;
import net.fabricmc.loader.api.ModContainer;
import net.minecraft.ChatFormatting;
import net.minecraft.client.Minecraft;
import net.minecraft.client.player.LocalPlayer;
import net.minecraft.commands.CommandBuildContext;
import net.minecraft.network.chat.Component;
import net.minecraft.network.chat.ComponentUtils;
import net.minecraft.network.chat.MutableComponent;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;

public class BedrockSeed implements ClientModInitializer {
    public static final String MOD_ID = "bedrock-seed";

    public static final Logger LOGGER = LogManager.getLogger(MOD_ID);

    private static final Minecraft minecraft = Minecraft.getInstance();
    private static boolean autoStartTriggered = false;

    static {
        // Initialise the perf trace before loading the native library so mod-init timing
        // covers native library extraction + System.load as well as Java initialisation.
        PerfTrace.init();
        PerfTrace.stageStart("mod_init", "mod_init_start");
        try {
            String libraryName = System.mapLibraryName("crack");
            ModContainer modContainer = FabricLoader.getInstance().getModContainer(MOD_ID).orElseThrow();
            Path crackPath;
            crackPath = Files.createTempFile(libraryName, "");
            crackPath.toFile().deleteOnExit();
            Files.copy(modContainer.findPath(libraryName).orElseThrow(), crackPath, StandardCopyOption.REPLACE_EXISTING);
            System.load(crackPath.toAbsolutePath().toString());
            // verify library is loaded successfully
            //noinspection ResultOfMethodCallIgnored
            BedrockNative.bedrockseed$crack$address();
            PerfTrace.event("native_library_loaded", "library", libraryName, "temp_path", crackPath.toString());
        } catch (IOException | RuntimeException e) {
            PerfTrace.event("mod_init_error", "error", e.toString());
            PerfTrace.finish("failed", 3, "native_library_load_failed: " + e);
            throw new RuntimeException(e);
        }
    }

    @Override
    public void onInitializeClient() {
        try {
            ClientCommandRegistrationCallback.EVENT.register(BedrockSeed::registerCommands);
            BlockDataManager.registerEvents();
            ClientPlayConnectionEvents.JOIN.register((handler, sender, client) -> onJoin(client));
            PerfTrace.event("mod_config",
                "autostart", RuntimeConfig.autostart(),
                "autoexit", RuntimeConfig.autoExit(),
                "kernel", RuntimeConfig.kernel(),
                "early_stop", RuntimeConfig.earlyStop(),
                "threads", RuntimeConfig.threads(),
                "beam", RuntimeConfig.beam(),
                "timeout_seconds", RuntimeConfig.timeoutSeconds(),
                "milestone", RuntimeConfig.milestone());
            PerfTrace.stageEnd("mod_init", "mod_init_end");
        } catch (Throwable t) {
            PerfTrace.event("mod_init_error", "error", t.toString());
            PerfTrace.finish("failed", 3, "mod_init_failed: " + t);
            throw t;
        }
    }

    private static void registerCommands(CommandDispatcher<FabricClientCommandSource> dispatcher, CommandBuildContext commandBuildContext) {
        BedrockCrackCommand.register(dispatcher);
    }

    private static void onJoin(Minecraft client) {
        try {
            LocalPlayer player = client.player;
            String name = player != null ? player.getName().getString() : "unknown";
            double x = player != null ? player.getX() : 0.0;
            double y = player != null ? player.getY() : 0.0;
            double z = player != null ? player.getZ() : 0.0;
            String dimension = player != null ? String.valueOf(player.level().dimension()) : "unknown";
            int renderDistance = client.options.renderDistance().get();
            PerfTrace.onJoin(name, x, y, z, dimension, renderDistance);
            if (RuntimeConfig.autostart() && !autoStartTriggered) {
                autoStartTriggered = true;
                // Execute on the client thread after the JOIN event has finished.
                client.execute(() -> dispatchAutoStart(client));
            }
        } catch (Throwable t) {
            PerfTrace.event("join_handler_error", "error", t.toString());
        }
    }

    private static void dispatchAutoStart(Minecraft client) {
        try {
            if (client.player == null) {
                PerfTrace.event("autostart_deferred", "reason", "no_player");
                return;
            }
            if (BlockDataManager.isCollecting() || PerfTrace.isTerminal()) {
                PerfTrace.event("autostart_skipped", "collecting", BlockDataManager.isCollecting(),
                    "terminal", PerfTrace.isTerminal());
                return;
            }
            int renderDistance = client.options.renderDistance().get();
            PerfTrace.event("autostart",
                "command", "bedrockcrack start",
                "render_distance", renderDistance,
                "x", Math.round(client.player.getX() * 1000.0) / 1000.0,
                "y", Math.round(client.player.getY() * 1000.0) / 1000.0,
                "z", Math.round(client.player.getZ() * 1000.0) / 1000.0);
            boolean dispatched = false;
            try {
                // Fabric's ClientPacketListener mixin intercepts sendCommand for client-side
                // commands, so this is the exact same dispatch path as a player typing the command.
                client.player.connection.sendCommand("bedrockcrack start");
                dispatched = BlockDataManager.isCollecting();
            } catch (Throwable t) {
                PerfTrace.event("autostart_command_error", "error", t.toString());
            }
            if (!dispatched) {
                PerfTrace.event("autostart_fallback", "reason", "client command did not start collection");
                BedrockCrackCommand.startFromClient(client);
            }
        } catch (Throwable t) {
            PerfTrace.event("autostart_error", "error", t.toString());
            if (!PerfTrace.isTerminal()) {
                boolean fin = PerfTrace.finish("failed", 3, "autostart_failed: " + t);
                if (fin) {
                    AutoExit.terminate(3);
                }
            }
        }
    }

    public static void displayMessage(Component component) {
        displayMessage(component, false);
    }

    public static void displayMessage(Component component, boolean onlyLog) {
        MutableComponent prefix = ComponentUtils.wrapInSquareBrackets(Component.literal(MOD_ID).withStyle(ChatFormatting.AQUA));
        LocalPlayer player = minecraft.player;
        if (onlyLog || player == null) {
            LOGGER.info(component.getString());
        } else {
            minecraft.schedule(() -> player.sendSystemMessage(prefix.append(" ").append(component)));
        }
    }
}
