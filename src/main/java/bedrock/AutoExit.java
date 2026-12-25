package bedrock;

import net.minecraft.client.Minecraft;

/**
 * Headless helper: after a terminal outcome PerfTrace has already emitted its records through
 * {@link BedrockSeed#LOGGER}; this asks the Minecraft client to stop gracefully on its own
 * thread and installs a watchdog that halts the JVM if the client shutdown does not finish in
 * time. Shutdown progress is reported through the same logger/PerfTrace channel.
 */
public final class AutoExit {
    private AutoExit() {
    }

    private static final long GRACE_MS = 20_000L;
    private static boolean started = false;

    public static synchronized void terminate(int exitCode) {
        if (!RuntimeConfig.autoExit()) {
            PerfTrace.event("autoexit_disabled", "exit_code", exitCode);
            return;
        }
        if (started) {
            return;
        }
        started = true;
        PerfTrace.event("autoexit_requested", "exit_code", exitCode, "grace_ms", GRACE_MS);

        Thread watchdog = new Thread(() -> {
            try {
                Thread.sleep(GRACE_MS);
            } catch (InterruptedException ignored) {
                // fall through to halt
            }
            PerfTrace.event("autoexit_halt", "exit_code", exitCode, "reason", "autoexit_grace_expired");
            Runtime.getRuntime().halt(exitCode);
        }, "BedrockSeed autoexit watchdog");
        watchdog.setDaemon(true);
        watchdog.start();

        try {
            Minecraft mc = Minecraft.getInstance();
            mc.execute(() -> {
                try {
                    PerfTrace.event("client_stop_begin");
                    // In 26.4 Minecraft.stop() only clears the running flag; close() performs the
                    // actual resource shutdown that the main loop would otherwise run in finally.
                    mc.stop();
                    PerfTrace.event("client_stop_returned");
                    mc.close();
                    PerfTrace.event("client_closed");
                } catch (Throwable t) {
                    BedrockSeed.LOGGER.error("Client stop failed", t);
                } finally {
                    PerfTrace.event("autoexit_halt", "exit_code", exitCode, "reason", "client_stopped");
                    Runtime.getRuntime().halt(exitCode);
                }
            });
        } catch (Throwable t) {
            BedrockSeed.LOGGER.error("Unable to schedule client stop", t);
            PerfTrace.event("autoexit_halt", "exit_code", exitCode, "reason", "client_stop_schedule_failed");
            Runtime.getRuntime().halt(exitCode);
        }
    }
}
