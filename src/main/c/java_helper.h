#pragma once

#include <cstdint>

template<typename... Args>
void sendUpdate(const char *update, bool onlyLog, Args... args);

// Structured perf bridge: calls BlockDataManager.nativePerfEvent(event, a..f) via JNI.
// A no-op if the Java bridge is unavailable (e.g. standalone harness builds).
void bedrockPerf(const char *event, uint64_t a = 0, uint64_t b = 0, uint64_t c = 0,
                 uint64_t d = 0, uint64_t e = 0, uint64_t f = 0);
