#pragma once
#include <cstdint>
void crackFP_baseline(uint64_t nextlong1, uint64_t nextlong2);
#ifdef BEDROCKSEED_X86_ISA_OBJECTS
// Only compiled/linked by x86-64 builds; baseline-only builds must not reference these.
void crackFP_avx2(uint64_t nextlong1, uint64_t nextlong2);
void crackFP_avx512(uint64_t nextlong1, uint64_t nextlong2);
#endif
