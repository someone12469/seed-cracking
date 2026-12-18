package bedrock;

import bedrock.command.BedrockCrackCommand;
import bedrock.generated.BedrockNative;
import com.mojang.brigadier.CommandDispatcher;
import net.fabricmc.api.ClientModInitializer;
import net.fabricmc.fabric.api.client.command.v2.ClientCommandRegistrationCallback;
import net.fabricmc.fabric.api.client.command.v2.FabricClientCommandSource;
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

    static {
        String kissatLibraryName = System.mapLibraryName("kissat");
        String libraryName = System.mapLibraryName("crack");
        ModContainer modContainer = FabricLoader.getInstance().getModContainer(MOD_ID).orElseThrow();
        Path kissatPath, crackPath;
        try {
            Path tempDir = Files.createTempDirectory("crack");
            tempDir.toFile().deleteOnExit();
            kissatPath = tempDir.resolve(kissatLibraryName);
            kissatPath.toFile().deleteOnExit();
            crackPath = tempDir.resolve(libraryName);
            crackPath.toFile().deleteOnExit();
            Files.copy(modContainer.findPath(kissatLibraryName).orElseThrow(), kissatPath, StandardCopyOption.REPLACE_EXISTING);
            Files.copy(modContainer.findPath(libraryName).orElseThrow(), crackPath, StandardCopyOption.REPLACE_EXISTING);
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
        System.load(kissatPath.toAbsolutePath().toString());
        System.load(crackPath.toAbsolutePath().toString());
        // verify library is loaded successfully
        //noinspection ResultOfMethodCallIgnored
        BedrockNative.bedrockseed$crack$address();
    }

    @Override
    public void onInitializeClient() {
        ClientCommandRegistrationCallback.EVENT.register(BedrockSeed::registerCommands);
        BlockDataManager.registerEvents();
    }

    private static void registerCommands(CommandDispatcher<FabricClientCommandSource> dispatcher, CommandBuildContext commandBuildContext) {
        BedrockCrackCommand.register(dispatcher);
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
