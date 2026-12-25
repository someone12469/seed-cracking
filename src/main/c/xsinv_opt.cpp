// A2 full-cover skipping kernel (A tier + R tier), integrated from
// work/xsinv-adaptive-kernel/a2_kernel.cpp (out2-only hot filter + independent
// true-output verifier).  Compile this TU with -mavx512f.
//
// A = {u(g)=0} (2^39 guesses), R = {g in S, u(g)=1} (2^34 guesses).
// A2 coverage is audited valid (H1 + C1-C4 + A0 + finite u/S facts); the
// out2-only bit-sliced filter is only a necessary prefilter. Every passing
// batch is recomputed through a separate verify function, and every reported
// state is checked by the exact two-output scalar verifier. No carry filter is
// used (it is not sound on A2's noncanonical A-hits).

// This translation unit is an x86-64 AVX-512-only object. The mod selects it at
// runtime (blocks.cpp, g_kernelMode + __builtin_cpu_supports). Baseline-only and
// non-x86 builds do not compile or link this file.
//
// Native stdout telemetry is OFF by default. Numeric kernel statistics are sent through
// bedrockPerf(...) and reach the standard Minecraft log through PerfTrace (no separate
// channel). Build with -DBEDROCKSEED_NATIVE_DEBUG to re-enable the raw K_SKIP_*/V_SKIP_*/
// EVENT text lines for standalone harness debugging; stderr remains errors-only.
#if !(defined(__x86_64__) || defined(_M_X64))
#error "xsinv_opt.cpp is an x86-64 AVX-512 object; baseline/non-x86 builds must not compile it"
#endif
#if !defined(__AVX512F__)
#error "xsinv_opt.cpp requires -mavx512f (or an equivalent AVX-512 build flag)"
#endif

#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <experimental/simd>
#include <mutex>
#include <set>
#include <string>
#include <utility>
#include <vector>
#include <immintrin.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#include "hq_cover_data.h"
#include "v_cover_data.h"
#include "vplus_cover_data.h"
#include "java_helper.h"

namespace a2skip {

namespace stdx = std::experimental;
using simd = stdx::native_simd<uint64_t>;
constexpr size_t SIMD_BITS = 64 * simd::size();
static_assert(SIMD_BITS == 512, "A2 skip kernel must be built with -mavx512f");

template <size_t... Inds>
constexpr void foreach(auto&& f, std::index_sequence<Inds...>) {
    (f.template operator()<Inds>(), ...);
}

using Clock = std::chrono::steady_clock;
static Clock::time_point g_process_start;
static bool g_process_start_set = false;

static inline void mark_process_start() {
    if (!g_process_start_set) {
        g_process_start = Clock::now();
        g_process_start_set = true;
    }
}

static inline double elapsed_seconds() {
    if (!g_process_start_set) mark_process_start();
    return std::chrono::duration<double>(Clock::now() - g_process_start).count();
}

static inline std::string utc_now_iso8601() {
    using namespace std::chrono;
    const auto now = system_clock::now();
    const auto ms = duration_cast<milliseconds>(now.time_since_epoch()).count();
    const std::time_t secs = static_cast<std::time_t>(ms / 1000);
    const int millis = static_cast<int>(ms % 1000);
    std::tm tm{};
#if defined(_WIN32)
    gmtime_s(&tm, &secs);
#else
    gmtime_r(&secs, &tm);
#endif
    char base[32];
    std::strftime(base, sizeof(base), "%Y-%m-%dT%H:%M:%S", &tm);
    char out[48];
    std::snprintf(out, sizeof(out), "%s.%03dZ", base, millis < 0 ? 0 : millis);
    return std::string(out);
}

static inline uint64_t unstafford13(uint64_t x) {
    x ^= x >> 31;
    x ^= x >> 62;
    x *= 3573116690164977347ULL;
    x ^= x >> 27;
    x ^= x >> 54;
    x *= 10871156337175269513ULL;
    x ^= x >> 30;
    x ^= x >> 60;
    return x;
}

static inline uint64_t xoro_output(uint64_t lo, uint64_t hi) {
    return std::rotl(lo + hi, 17) + lo;
}

static inline void xoro_step(uint64_t lo, uint64_t hi, uint64_t& lo2, uint64_t& hi2) {
    const uint64_t t = lo ^ hi;
    lo2 = std::rotl(lo, 49) ^ t ^ (t << 21);
    hi2 = std::rotl(t, 28);
}

static inline uint64_t third_output(uint64_t lo, uint64_t hi) {
    uint64_t lo2, hi2, lo3, hi3;
    xoro_step(lo, hi, lo2, hi2);
    xoro_step(lo2, hi2, lo3, hi3);
    return xoro_output(lo3, hi3);
}

static inline uint64_t carry_out_mask(uint64_t x, uint64_t y, uint64_t sum) {
    return (x & y) | ((x ^ y) & ~sum);
}

static uint64_t canonical_guess(uint64_t lo, uint64_t hi) {
    const uint64_t t = lo ^ hi;
    const uint64_t lo2 = std::rotl(lo, 49) ^ t ^ (t << 21);
    const uint64_t hi2 = std::rotl(t, 28);
    const uint64_t sum1 = lo + hi;
    const uint64_t sum2 = lo2 + hi2;
    const uint64_t rot2 = std::rotl(sum2, 17);
    const uint64_t out2 = rot2 + lo2;
    const uint64_t ca1 = carry_out_mask(lo, hi, sum1);
    const uint64_t ca2 = carry_out_mask(lo2, hi2, sum2);
    const uint64_t cb2 = carry_out_mask(rot2, lo2, out2);
    uint64_t g = 0;
    auto put = [&](unsigned index, uint64_t word, unsigned bit) {
        g |= ((word >> bit) & 1ULL) << index;
    };
    put(0, lo, 51);  put(1, lo, 19);
    put(2, hi, 47);  put(3, hi, 36);  put(4, hi, 33);  put(5, hi, 1);
    put(6, lo2, 50); put(7, lo2, 40); put(8, lo2, 39);
    put(9, lo2, 33); put(10, lo2, 32); put(11, lo2, 15);
    put(12, hi2, 60); put(13, hi2, 58); put(14, hi2, 45);
    put(15, hi2, 43); put(16, hi2, 41); put(17, hi2, 18);
    put(18, hi2, 16); put(19, hi2, 12); put(20, hi2, 0);
    put(21, ca1, 46); put(22, ca1, 29); put(23, ca1, 14); put(24, ca1, 12);
    put(25, sum1, 63); put(26, sum1, 50); put(27, sum1, 49); put(28, sum1, 47);
    put(29, sum1, 35); put(30, sum1, 31); put(31, sum1, 14); put(32, sum1, 0);
    put(33, ca2, 32); put(34, ca2, 14);
    put(35, sum2, 48); put(36, sum2, 18);
    put(37, cb2, 49); put(38, cb2, 31); put(39, cb2, 14);
    return g;
}

static inline bool in_A(uint64_t g) {
    return (((g >> 22) ^ (g >> 24) ^ (g >> 25) ^ (g >> 37) ^ (g >> 38)) & 1ULL) == 0;
}
static inline bool in_S(uint64_t g) {
    return ((g >> 16) & 1ULL) == 0 && (((g >> 23) ^ (g >> 31)) & 1ULL) == 0 &&
           (((g >> 24) ^ (g >> 31)) & 1ULL) == 0 && (((g >> 33) ^ (g >> 37)) & 1ULL) == 0 &&
           (((g >> 34) ^ (g >> 38)) & 1ULL) == 0;
}

static inline uint64_t map_A(uint64_t x) {
    const uint64_t g = ((x >> 22) << 23) | (x & ((1ULL << 22) - 1));
    return g | ((((g >> 24) ^ (g >> 25) ^ (g >> 37) ^ (g >> 38)) & 1ULL) << 22);
}

static inline uint64_t map_R(uint64_t x) {
    uint64_t g = 0;
    g |= x & 0xffffULL;
    g |= ((x >> 16) & 0x1fULL) << 17;
    g |= ((x >> 21) & 1ULL) << 23;
    g |= ((x >> 22) & 0x3fULL) << 25;
    g |= ((x >> 28) & 1ULL) << 32;
    g |= ((x >> 29) & 0x1fULL) << 35;
    g |= ((((g >> 23) ^ (g >> 25) ^ (g >> 37) ^ (g >> 38) ^ 1ULL) & 1ULL) << 22);
    g |= ((g >> 23) & 1ULL) << 24;
    g |= ((g >> 23) & 1ULL) << 31;
    g |= ((g >> 37) & 1ULL) << 33;
    g |= ((g >> 38) & 1ULL) << 34;
    return g;
}

static inline void fill_guess_bits_contig(simd guess_bits[64], uint64_t gbase) {
    foreach([&]<size_t i> {
        if constexpr (i >= 9) {
            guess_bits[i] = simd(uint64_t{0}) - simd((gbase >> i) & 1ULL);
        } else if constexpr (i >= 6) {
            guess_bits[i] = simd([]<size_t j>(std::integral_constant<size_t, j>) {
                return (j >> (i - 6)) & 1 ? ~uint64_t{} : uint64_t{};
            });
        } else {
            guess_bits[i] = [] consteval {
                uint64_t x = 0;
                for (size_t j = 0; j < 64; ++j)
                    x |= uint64_t((j >> i) & 1) << j;
                return x;
            }();
        }
    }, std::make_index_sequence<40>{});
}

static uint64_t g_out1 = 0, g_out2 = 0;
static simd G1_out[64], G2_out[64];

struct Event {
    std::string time_utc;
    double time_elapsed_s = 0.0;
    uint64_t seq = 0;
    char tier = 'a';
    uint64_t ordinal = 0;
    uint64_t guess = 0, lo = 0, hi = 0, third_out = 0;
    bool canonical = false, third_match = false, seed_match = false, member = false;
    uint64_t world_seed = 0;
};

struct Run {
    bool no_events = false;
    bool early_stop = false;
    bool third_membership = false;
    uint64_t third_target = 0;
    std::mutex event_mu;
    std::vector<Event> events;
    std::atomic<uint64_t> filter_passes{0};
    std::atomic<bool> stop{false};
};

static void check_state(uint64_t lo, uint64_t hi, uint64_t guess, char tier,
                        uint64_t ordinal, Run& run) {
    if (xoro_output(lo, hi) != g_out1) return;
    uint64_t lo2, hi2;
    xoro_step(lo, hi, lo2, hi2);
    if (xoro_output(lo2, hi2) != g_out2) return;
    if (run.stop.load(std::memory_order_acquire)) return;

    Event e;
    e.tier = tier;
    e.ordinal = ordinal;
    e.guess = guess;
    e.lo = lo;
    e.hi = hi;
    e.third_out = third_output(lo, hi);
    e.canonical = canonical_guess(lo, hi) == guess;
    e.third_match = run.third_membership && (e.third_out == run.third_target);
    e.seed_match = unstafford13(hi) - unstafford13(lo) == 0x9e3779b97f4a7c15ULL;
    if (e.seed_match) e.world_seed = unstafford13(lo) ^ 0x6a09e667f3bcc909ULL;
    e.member = run.third_membership ? e.third_match : e.seed_match;

    {
        std::lock_guard<std::mutex> lock(run.event_mu);
        if (run.stop.load(std::memory_order_acquire)) return;
        e.time_elapsed_s = elapsed_seconds();
        e.time_utc = utc_now_iso8601();
        e.seq = run.events.size();
        run.events.push_back(e);
#ifdef BEDROCKSEED_NATIVE_DEBUG
        if (!run.no_events) {
            char ws[32];
            if (e.seed_match) std::snprintf(ws, sizeof(ws), "0x%016llx", (unsigned long long)e.world_seed);
            else std::snprintf(ws, sizeof(ws), "none");
            const char* tm = !run.third_membership ? "na" : (e.third_match ? "1" : "0");
            std::printf("EVENT time_utc=%s elapsed_s=%.6f seq=%llu tier=%c ordinal=%llu "
                        "guess=0x%010llx lo=0x%016llx hi=0x%016llx canonical=%d third_out=0x%016llx "
                        "third_match=%s seed_match=%d world_seed=%s member=%d\n",
                        e.time_utc.c_str(), e.time_elapsed_s, (unsigned long long)e.seq, e.tier,
                        (unsigned long long)e.ordinal, (unsigned long long)e.guess,
                        (unsigned long long)e.lo, (unsigned long long)e.hi,
                        e.canonical ? 1 : 0, (unsigned long long)e.third_out, tm,
                        e.seed_match ? 1 : 0, ws, e.member ? 1 : 0);
            std::fflush(stdout);
        }
#endif
        if (run.early_stop && e.member) run.stop.store(true, std::memory_order_release);
        // Structured perf bridge: every exact two-output hit and world seed is reported to
        // the standard mod log; the chat-side messages keep their upstream semantics.
        bedrockPerf("two_output_hit_opt", e.lo, e.hi, e.guess, e.ordinal,
                    (uint64_t)(unsigned char)e.tier, e.canonical ? 1 : 0);
        sendUpdate("commands.bedrockcrack.foundCandidate", true, e.lo, e.hi, e.guess);
        if (e.seed_match) {
            bedrockPerf("world_seed", e.world_seed, e.lo, e.hi, e.guess, 1, 0);
            sendUpdate("commands.bedrockcrack.foundWorldSeed", false, e.world_seed);
        }
    }
}

// Hot out2-only bit-sliced filter (exact V==7 kernel from the adaptive-kernel
// report/prototype).  It uses the verified 600-statement block, then computes
// only the S2-side output adder and compares all 64 bits with target out2.
// It returns true for a batch if any lane could match; the separate verifier
// below enforces both true outputs on every lane.
[[gnu::flatten, gnu::noinline]]
static bool a2_batch_out2(uint64_t gbase) {
    simd S1_lo[64], S1_hi[64], S1_ca[64], S1_is[64], S1_cb[64];
    simd S2_lo[64], S2_hi[64], S2_ca[64], S2_is[64], S2_cb[64];
    simd guess_bits[64];
    fill_guess_bits_contig(guess_bits, gbase);
#include "a2_gen_block.inc"

    simd sum3[64], sum4[64];
    simd carry{};
    foreach([&]<size_t i> {
        simd a = S2_lo[i], b = S2_hi[i], c = carry;
        sum3[i] = a ^ b ^ c;
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<64>{});
    carry = simd{};
    simd alive2 = ~simd{};
    foreach([&]<size_t i> {
        simd a = sum3[(i + 47) & 63], b = S2_lo[i], c = carry;
        sum4[i] = a ^ b ^ c;
        alive2 &= ~(sum4[i] ^ G2_out[i]);
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<64>{});
    return stdx::reduce(alive2, std::bit_or<>{}) != 0;
}

[[gnu::flatten, gnu::noinline]]
static void a2_verify_batch(uint64_t gbase, char tier, uint64_t x, Run& run) {
    simd S1_lo[64], S1_hi[64], S1_ca[64], S1_is[64], S1_cb[64];
    simd S2_lo[64], S2_hi[64], S2_ca[64], S2_is[64], S2_cb[64];
    simd guess_bits[64];
    fill_guess_bits_contig(guess_bits, gbase);
#include "a2_gen_block.inc"

    // Same bit-sliced extraction as the original harness FULL path.  This runs
    // only on rare filter passes, so it stays in a separate noinline function.
    for (uint64_t j = 0; j < SIMD_BITS; ++j) {
        uint64_t lo = 0, hi = 0;
        for (int i = 0; i < 64; ++i) {
            lo |= (static_cast<uint64_t>(S1_lo[i][j / 64]) >> (j % 64) & 1ULL) << i;
            hi |= (static_cast<uint64_t>(S1_hi[i][j / 64]) >> (j % 64) & 1ULL) << i;
        }
        check_state(lo, hi, gbase + j, tier, x + j, run);
    }
}

static void scan_tier(char tier, uint64_t start, uint64_t count, int threads,
                      Run& run, double& seconds, uint64_t& filter_passes,
                      size_t& events_done, uint64_t& batches_done) {
    const auto t0 = Clock::now();
    const uint64_t end = start + count;
    std::atomic<uint64_t> fp{0};
    uint64_t counted_batches = 0;
    if (tier == 'a') {
#ifdef _OPENMP
#pragma omp parallel for schedule(static) reduction(+:counted_batches) num_threads(threads)
#endif
        for (uint64_t x = start; x < end; x += SIMD_BITS) {
            ++counted_batches;
            const uint64_t gb = map_A(x);
            if (a2_batch_out2(gb)) {
                fp.fetch_add(1, std::memory_order_relaxed);
                a2_verify_batch(gb, tier, x, run);
            }
        }
    } else {
#ifdef _OPENMP
#pragma omp parallel for schedule(static) reduction(+:counted_batches) num_threads(threads)
#endif
        for (uint64_t x = start; x < end; x += SIMD_BITS) {
            ++counted_batches;
            const uint64_t gb = map_R(x);
            if (a2_batch_out2(gb)) {
                fp.fetch_add(1, std::memory_order_relaxed);
                a2_verify_batch(gb, tier, x, run);
            }
        }
    }
    seconds = std::chrono::duration<double>(Clock::now() - t0).count();
    filter_passes = fp.load(std::memory_order_relaxed);
    events_done = run.events.size();
    batches_done = counted_batches;
}

static std::string hex10_or_none(bool have, uint64_t v) {
    if (!have) return "none";
    char b[32];
    std::snprintf(b, sizeof(b), "0x%010llx", (unsigned long long)v);
    return std::string(b);
}

static std::string hex16_or_none(bool have, uint64_t v) {
    if (!have) return "none";
    char b[32];
    std::snprintf(b, sizeof(b), "0x%016llx", (unsigned long long)v);
    return std::string(b);
}

static int run_a2(uint64_t out1, uint64_t out2, int threads, bool no_events,
                  uint64_t a_start, uint64_t a_count,
                  uint64_t r_start, uint64_t r_count) {
    constexpr uint64_t A_TOTAL = 1ULL << 39;
    constexpr uint64_t R_TOTAL = 1ULL << 34;
    if ((a_start & (SIMD_BITS - 1)) != 0 || (a_count & (SIMD_BITS - 1)) != 0 ||
        (r_start & (SIMD_BITS - 1)) != 0 || (r_count & (SIMD_BITS - 1)) != 0 ||
        a_start > A_TOTAL || a_count > A_TOTAL - a_start ||
        r_start > R_TOTAL || r_count > R_TOTAL - r_start) {
        std::fprintf(stderr, "A2_CONFIG_ERROR: unaligned or out-of-range A/R candidate window\n");
        return 2;
    }
    mark_process_start();
#ifdef _OPENMP
    omp_set_dynamic(0);
    omp_set_num_threads(threads);
#endif
    g_out1 = out1;
    g_out2 = out2;
    foreach([&]<size_t i> {
        G1_out[i] = ((out1 >> i) & 1ULL) ? ~simd{} : simd{};
        G2_out[i] = ((out2 >> i) & 1ULL) ? ~simd{} : simd{};
    }, std::make_index_sequence<64>{});

    Run run;
    run.no_events = no_events;
    [[maybe_unused]] const bool full_cover = (a_start == 0 && a_count == A_TOTAL &&
                             r_start == 0 && r_count == R_TOTAL);
    [[maybe_unused]] const uint64_t candidates = a_count + r_count;
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("A2_SKIP_CONFIG mode=A2_PROVEN_A_PLUS_R_OUT2_FILTER out1=0x%016llx "
                "out2=0x%016llx threads=%d a_start=0x%llx a_count=%llu "
                "r_start=0x%llx r_count=%llu full_cover=%d\n",
                (unsigned long long)out1, (unsigned long long)out2, threads,
                (unsigned long long)a_start, (unsigned long long)a_count,
                (unsigned long long)r_start, (unsigned long long)r_count,
                full_cover ? 1 : 0);
    std::fflush(stdout);
#endif

    [[maybe_unused]] const auto t0 = Clock::now();
    double a_seconds = 0.0, r_seconds = 0.0;
    uint64_t a_fp = 0, r_fp = 0;
    uint64_t a_batches_done = 0, r_batches_done = 0;
    size_t a_events = 0, r_events = 0;
    scan_tier('a', a_start, a_count, threads, run, a_seconds, a_fp, a_events, a_batches_done);
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("A2_SKIP_TIER tier=a start=0x%llx count=%llu batches_planned=%llu "
                "batches_counted=%llu seconds=%.6f candidates_per_second=%.3f "
                "filter_passes=%llu events=%zu\n",
                (unsigned long long)a_start, (unsigned long long)a_count,
                (unsigned long long)(a_count / SIMD_BITS),
                (unsigned long long)a_batches_done, a_seconds,
                a_seconds > 0.0 ? double(a_count) / a_seconds : 0.0,
                (unsigned long long)a_fp, a_events);
    std::fflush(stdout);
#endif
    scan_tier('r', r_start, r_count, threads, run, r_seconds, r_fp, r_events, r_batches_done);
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("A2_SKIP_TIER tier=r start=0x%llx count=%llu batches_planned=%llu "
                "batches_counted=%llu seconds=%.6f candidates_per_second=%.3f "
                "filter_passes=%llu events=%zu\n",
                (unsigned long long)r_start, (unsigned long long)r_count,
                (unsigned long long)(r_count / SIMD_BITS),
                (unsigned long long)r_batches_done, r_seconds,
                r_seconds > 0.0 ? double(r_count) / r_seconds : 0.0,
                (unsigned long long)r_fp, run.events.size() - a_events);
    std::fflush(stdout);
#endif
#ifdef BEDROCKSEED_NATIVE_DEBUG
    const double seconds = std::chrono::duration<double>(Clock::now() - t0).count();
    const uint64_t candidates_processed = (a_batches_done + r_batches_done) * SIMD_BITS;
    const bool coverage_complete = (a_batches_done == a_count / SIMD_BITS &&
                                    r_batches_done == r_count / SIMD_BITS);
    const bool full_cover_complete = full_cover && coverage_complete;

    const std::vector<Event>& evs = run.events;
    std::set<std::pair<uint64_t, uint64_t>> states, canonical_states;
    std::set<std::pair<uint64_t, uint64_t>> member_states, canonical_member_states;
    uint64_t canonical_hits = 0, member_hits = 0, canonical_member_hits = 0;
    bool have_two = false, have_canonical = false, have_member = false;
    uint64_t first_two = 0, first_canonical = 0, first_member = 0;
    std::string first_member_utc = "none";
    std::string first_member_elapsed = "none";
    uint64_t first_member_seed = 0;
    for (const Event& e : evs) {
        states.insert({e.lo, e.hi});
        if (!have_two) { have_two = true; first_two = e.guess; }
        if (e.canonical) {
            ++canonical_hits;
            canonical_states.insert({e.lo, e.hi});
            if (!have_canonical) { have_canonical = true; first_canonical = e.guess; }
        }
        if (e.member) {
            ++member_hits;
            member_states.insert({e.lo, e.hi});
            if (!have_member) {
                have_member = true;
                first_member = e.guess;
                first_member_utc = e.time_utc;
                char b[32];
                std::snprintf(b, sizeof(b), "%.6f", e.time_elapsed_s);
                first_member_elapsed = b;
                first_member_seed = e.world_seed;
            }
            if (e.canonical) {
                ++canonical_member_hits;
                canonical_member_states.insert({e.lo, e.hi});
            }
        }
    }
    const std::string summary_utc = utc_now_iso8601();
    const double harness_elapsed = elapsed_seconds();
    std::printf(
        "A2_SKIP_SUMMARY mode=A2_PROVEN_A_PLUS_R_OUT2_FILTER out1=0x%016llx "
        "out2=0x%016llx threads=%d a_candidates=%llu r_candidates=%llu "
        "candidates_planned=%llu candidates_processed=%llu a_batches=%llu r_batches=%llu "
        "coverage_complete=%d full_cover_complete=%d all_hit_enumeration_complete=0 "
        "canonical_enumeration_complete=%d elapsed_seconds=%.9f candidates_per_second=%.3f "
        "two_output_hits_observed=%zu canonical_hits_observed=%llu "
        "noncanonical_hits_observed=%llu two_output_states_observed=%zu "
        "canonical_states_observed=%zu member_hits_observed=%llu member_states_observed=%zu "
        "canonical_member_hits_observed=%llu canonical_member_states_observed=%zu "
        "first_two_output_guess=%s first_canonical_guess=%s first_member_guess=%s "
        "first_member_time_utc=%s first_member_elapsed_s=%s first_member_world_seed=%s "
        "summary_time_utc=%s harness_elapsed_s=%.6f filter_passes_a=%llu filter_passes_r=%llu "
        "events_tier_a=%zu events_tier_r=%zu\n",
        (unsigned long long)out1, (unsigned long long)out2, threads,
        (unsigned long long)a_count, (unsigned long long)r_count,
        (unsigned long long)candidates, (unsigned long long)candidates_processed,
        (unsigned long long)a_batches_done, (unsigned long long)r_batches_done,
        coverage_complete ? 1 : 0, full_cover_complete ? 1 : 0,
        full_cover_complete ? 1 : 0,
        seconds, seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
        evs.size(), (unsigned long long)canonical_hits,
        (unsigned long long)(evs.size() - canonical_hits), states.size(),
        canonical_states.size(), (unsigned long long)member_hits, member_states.size(),
        (unsigned long long)canonical_member_hits, canonical_member_states.size(),
        hex10_or_none(have_two, first_two).c_str(),
        hex10_or_none(have_canonical, first_canonical).c_str(),
        hex10_or_none(have_member, first_member).c_str(),
        first_member_utc.c_str(), first_member_elapsed.c_str(),
        hex16_or_none(have_member && first_member_seed != 0, first_member_seed).c_str(),
        summary_utc.c_str(), harness_elapsed,
        (unsigned long long)a_fp, (unsigned long long)r_fp,
        a_events, run.events.size() - a_events);
    std::fflush(stdout);
#endif
    return 0;
}

// H_Q safe cover: 15/32 N = 480*2^30 candidates, using only the audited A2
// premises H1+C1-C4+A0.  Same out2-only hot filter and true scalar verifier.
static int run_hq(uint64_t out1, uint64_t out2, int threads, bool no_events,
                  uint64_t blocks, uint64_t xb0) {
    constexpr uint64_t MAX_BLOCKS = 1ULL << 18;
    if (blocks == 0 || blocks > MAX_BLOCKS || xb0 > MAX_BLOCKS - blocks) {
        std::fprintf(stderr, "HQ_CONFIG_ERROR: invalid blocks/xb0 window\n");
        return 2;
    }
    mark_process_start();
#ifdef _OPENMP
    omp_set_dynamic(0);
    omp_set_num_threads(threads);
#endif
    g_out1 = out1;
    g_out2 = out2;
    foreach([&]<size_t i> {
        G1_out[i] = ((out1 >> i) & 1ULL) ? ~simd{} : simd{};
        G2_out[i] = ((out2 >> i) & 1ULL) ? ~simd{} : simd{};
    }, std::make_index_sequence<64>{});

    uint64_t cover_sum = 0;
    for (int t = 0; t < HQ_NT; ++t) cover_sum += HQ_COVER_COUNT[t];
    const uint64_t units = blocks * HQ_NT;
    const uint64_t planned_batches = blocks * cover_sum;
    [[maybe_unused]] const uint64_t candidates_planned = planned_batches * SIMD_BITS;
    Run run;
    run.no_events = no_events;
    [[maybe_unused]] const bool full_cover = (blocks == MAX_BLOCKS && xb0 == 0);
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("HQ_SKIP_BEGIN mode=H_Q_SAFE_A2_PREMISES out1=0x%016llx out2=0x%016llx "
                "threads=%d blocks_per_type=%llu xb0=0x%llx units=%llu "
                "candidates_planned=%llu full_cover=%d\n",
                (unsigned long long)out1, (unsigned long long)out2, threads,
                (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, (unsigned long long)candidates_planned,
                full_cover ? 1 : 0);
    std::fflush(stdout);
#endif

    const auto t0 = Clock::now();
    uint64_t counted_batches = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(static,1) reduction(+:counted_batches) num_threads(threads)
#endif
    for (uint64_t idx = 0; idx < units; ++idx) {
        const int t = static_cast<int>(idx / blocks);
        const uint64_t xb = xb0 + (idx % blocks);
        uint64_t u = HQ_BASE[t];
        for (int j = 0; j < 18; ++j)
            if ((xb >> j) & 1ULL) u ^= HQ_BASIS[9 + j];
        const uint32_t off0 = HQ_OFF[t], off1 = HQ_OFF[t + 1];
        for (uint32_t k = off0; k < off1; ++k) {
            ++counted_batches;
            const uint64_t gb = u ^ HQ_DELTA[k];
            if (a2_batch_out2(gb)) {
                run.filter_passes.fetch_add(1, std::memory_order_relaxed);
                a2_verify_batch(gb, 'q', idx * 1024ULL + k, run);
            }
        }
    }
    [[maybe_unused]] const double seconds = std::chrono::duration<double>(Clock::now() - t0).count();
    [[maybe_unused]] const uint64_t candidates_processed = counted_batches * SIMD_BITS;
    const bool coverage_complete = counted_batches == planned_batches;
    [[maybe_unused]] const bool full_cover_complete = full_cover && coverage_complete;
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("HQ_SKIP_STATS blocks_per_type=%llu xb0=0x%llx units=%llu "
                "planned_batches=%llu counted_batches=%llu candidates_planned=%llu "
                "candidates_processed=%llu seconds=%.9f candidates_per_second=%.3f "
                "filter_passes=%llu events=%zu\n",
                (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, (unsigned long long)planned_batches,
                (unsigned long long)counted_batches,
                (unsigned long long)candidates_planned,
                (unsigned long long)candidates_processed, seconds,
                seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
                (unsigned long long)run.filter_passes.load(std::memory_order_relaxed),
                run.events.size());
    std::fflush(stdout);

    const std::vector<Event>& evs = run.events;
    std::set<std::pair<uint64_t, uint64_t>> states, canonical_states;
    std::set<std::pair<uint64_t, uint64_t>> member_states, canonical_member_states;
    uint64_t canonical_hits = 0, member_hits = 0, canonical_member_hits = 0;
    bool have_two = false, have_canonical = false, have_member = false;
    uint64_t first_two = 0, first_canonical = 0, first_member = 0;
    std::string first_member_utc = "none", first_member_elapsed = "none";
    uint64_t first_member_seed = 0;
    for (const Event& e : evs) {
        states.insert({e.lo, e.hi});
        if (!have_two) { have_two = true; first_two = e.guess; }
        if (e.canonical) {
            ++canonical_hits;
            canonical_states.insert({e.lo, e.hi});
            if (!have_canonical) { have_canonical = true; first_canonical = e.guess; }
        }
        if (e.member) {
            ++member_hits;
            member_states.insert({e.lo, e.hi});
            if (!have_member) {
                have_member = true;
                first_member = e.guess;
                first_member_utc = e.time_utc;
                char b[32];
                std::snprintf(b, sizeof(b), "%.6f", e.time_elapsed_s);
                first_member_elapsed = b;
                first_member_seed = e.world_seed;
            }
            if (e.canonical) {
                ++canonical_member_hits;
                canonical_member_states.insert({e.lo, e.hi});
            }
        }
    }
    const std::string summary_utc = utc_now_iso8601();
    const double harness_elapsed = elapsed_seconds();
    std::printf(
        "HQ_SKIP_SUMMARY mode=H_Q_SAFE_A2_PREMISES out1=0x%016llx out2=0x%016llx "
        "threads=%d blocks_per_type=%llu xb0=0x%llx units=%llu "
        "planned_batches=%llu counted_batches=%llu candidates_planned=%llu "
        "candidates_processed=%llu coverage_complete=%d full_cover_complete=%d "
        "all_hit_enumeration_complete=0 canonical_enumeration_complete=%d "
        "elapsed_seconds=%.9f candidates_per_second=%.3f two_output_hits_observed=%zu "
        "canonical_hits_observed=%llu noncanonical_hits_observed=%llu "
        "two_output_states_observed=%zu canonical_states_observed=%zu "
        "member_hits_observed=%llu member_states_observed=%zu "
        "canonical_member_hits_observed=%llu canonical_member_states_observed=%zu "
        "first_two_output_guess=%s first_canonical_guess=%s first_member_guess=%s "
        "first_member_time_utc=%s first_member_elapsed_s=%s first_member_world_seed=%s "
        "summary_time_utc=%s harness_elapsed_s=%.6f filter_passes=%llu\n",
        (unsigned long long)out1, (unsigned long long)out2, threads,
        (unsigned long long)blocks, (unsigned long long)xb0, (unsigned long long)units,
        (unsigned long long)planned_batches, (unsigned long long)counted_batches,
        (unsigned long long)candidates_planned, (unsigned long long)candidates_processed,
        coverage_complete ? 1 : 0, full_cover_complete ? 1 : 0,
        full_cover_complete ? 1 : 0, seconds,
        seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
        evs.size(), (unsigned long long)canonical_hits,
        (unsigned long long)(evs.size() - canonical_hits), states.size(),
        canonical_states.size(), (unsigned long long)member_hits, member_states.size(),
        (unsigned long long)canonical_member_hits, canonical_member_states.size(),
        hex10_or_none(have_two, first_two).c_str(),
        hex10_or_none(have_canonical, first_canonical).c_str(),
        hex10_or_none(have_member, first_member).c_str(),
        first_member_utc.c_str(), first_member_elapsed.c_str(),
        hex16_or_none(have_member && first_member_seed != 0, first_member_seed).c_str(),
        summary_utc.c_str(), harness_elapsed,
        (unsigned long long)run.filter_passes.load(std::memory_order_relaxed));
    std::fflush(stdout);
#endif
    return 0;
}

// H_C cover: 29/64 N = 464*2^30 candidates, adding the audited one-way
// G1/G6/G8 activity-to-formula facts and the per-fixed-output o1[30] C bit.
static int run_hc(uint64_t out1, uint64_t out2, int threads, bool no_events,
                  uint64_t blocks, uint64_t xb0) {
    constexpr uint64_t MAX_BLOCKS = 1ULL << 17;
    if (blocks == 0 || blocks > MAX_BLOCKS || xb0 > MAX_BLOCKS - blocks) {
        std::fprintf(stderr, "HC_CONFIG_ERROR: invalid blocks/xb0 window\n");
        return 2;
    }
    mark_process_start();
#ifdef _OPENMP
    omp_set_dynamic(0);
    omp_set_num_threads(threads);
#endif
    g_out1 = out1;
    g_out2 = out2;
    foreach([&]<size_t i> {
        G1_out[i] = ((out1 >> i) & 1ULL) ? ~simd{} : simd{};
        G2_out[i] = ((out2 >> i) & 1ULL) ? ~simd{} : simd{};
    }, std::make_index_sequence<64>{});

    uint64_t cover_sum = 0;
    for (int t = 0; t < HC_NT; ++t) cover_sum += HC_COVER_COUNT[t];
    const uint64_t units = blocks * HC_NT;
    const uint64_t planned_batches = blocks * cover_sum;
    [[maybe_unused]] const uint64_t candidates_planned = planned_batches * SIMD_BITS;
    const uint64_t o1bit = (out1 >> 30) & 1ULL;
    Run run;
    run.no_events = no_events;
    [[maybe_unused]] const bool full_cover = (blocks == MAX_BLOCKS && xb0 == 0);
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("HC_SKIP_BEGIN mode=H_C_AUDITED_ONE_WAY_G1_G6_G8 out1=0x%016llx "
                "out2=0x%016llx threads=%d blocks_per_type=%llu xb0=0x%llx units=%llu "
                "candidates_planned=%llu full_cover=%d\n",
                (unsigned long long)out1, (unsigned long long)out2, threads,
                (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, (unsigned long long)candidates_planned,
                full_cover ? 1 : 0);
    std::fflush(stdout);
#endif

    const auto t0 = Clock::now();
    uint64_t counted_batches = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(static,1) reduction(+:counted_batches) num_threads(threads)
#endif
    for (uint64_t idx = 0; idx < units; ++idx) {
        const int t = static_cast<int>(idx / blocks);
        const uint64_t xb = xb0 + (idx % blocks);
        const int tb = (t & 7) | ((((t >> 3) & 1) ^ static_cast<int>(o1bit)) << 3);
        uint64_t u = HC_BASE[tb];
        for (int j = 0; j < 17; ++j)
            if ((xb >> j) & 1ULL) u ^= HC_BASIS[9 + j];
        const uint32_t off0 = HC_OFF[t], off1 = HC_OFF[t + 1];
        for (uint32_t k = off0; k < off1; ++k) {
            ++counted_batches;
            const uint64_t gb = u ^ HC_DELTA[k];
            if (a2_batch_out2(gb)) {
                run.filter_passes.fetch_add(1, std::memory_order_relaxed);
                a2_verify_batch(gb, 'c', idx * 1024ULL + k, run);
            }
        }
    }
    [[maybe_unused]] const double seconds = std::chrono::duration<double>(Clock::now() - t0).count();
    [[maybe_unused]] const uint64_t candidates_processed = counted_batches * SIMD_BITS;
    const bool coverage_complete = counted_batches == planned_batches;
    [[maybe_unused]] const bool full_cover_complete = full_cover && coverage_complete;
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("HC_SKIP_STATS blocks_per_type=%llu xb0=0x%llx units=%llu "
                "planned_batches=%llu counted_batches=%llu candidates_planned=%llu "
                "candidates_processed=%llu seconds=%.9f candidates_per_second=%.3f "
                "filter_passes=%llu events=%zu\n",
                (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, (unsigned long long)planned_batches,
                (unsigned long long)counted_batches, (unsigned long long)candidates_planned,
                (unsigned long long)candidates_processed, seconds,
                seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
                (unsigned long long)run.filter_passes.load(std::memory_order_relaxed),
                run.events.size());
    std::fflush(stdout);

    const std::vector<Event>& evs = run.events;
    std::set<std::pair<uint64_t, uint64_t>> states, canonical_states;
    std::set<std::pair<uint64_t, uint64_t>> member_states, canonical_member_states;
    uint64_t canonical_hits = 0, member_hits = 0, canonical_member_hits = 0;
    bool have_two = false, have_canonical = false, have_member = false;
    uint64_t first_two = 0, first_canonical = 0, first_member = 0, first_member_seed = 0;
    std::string first_member_utc = "none", first_member_elapsed = "none";
    for (const Event& e : evs) {
        states.insert({e.lo, e.hi});
        if (!have_two) { have_two = true; first_two = e.guess; }
        if (e.canonical) {
            ++canonical_hits;
            canonical_states.insert({e.lo, e.hi});
            if (!have_canonical) { have_canonical = true; first_canonical = e.guess; }
        }
        if (e.member) {
            ++member_hits;
            member_states.insert({e.lo, e.hi});
            if (!have_member) {
                have_member = true;
                first_member = e.guess;
                first_member_utc = e.time_utc;
                char b[32];
                std::snprintf(b, sizeof(b), "%.6f", e.time_elapsed_s);
                first_member_elapsed = b;
                first_member_seed = e.world_seed;
            }
            if (e.canonical) {
                ++canonical_member_hits;
                canonical_member_states.insert({e.lo, e.hi});
            }
        }
    }
    const std::string summary_utc = utc_now_iso8601();
    const double harness_elapsed = elapsed_seconds();
    std::printf(
        "HC_SKIP_SUMMARY mode=H_C_AUDITED_ONE_WAY_G1_G6_G8 out1=0x%016llx out2=0x%016llx "
        "threads=%d blocks_per_type=%llu xb0=0x%llx units=%llu planned_batches=%llu "
        "counted_batches=%llu candidates_planned=%llu candidates_processed=%llu "
        "coverage_complete=%d full_cover_complete=%d all_hit_enumeration_complete=0 "
        "canonical_enumeration_complete=%d elapsed_seconds=%.9f candidates_per_second=%.3f "
        "two_output_hits_observed=%zu canonical_hits_observed=%llu "
        "noncanonical_hits_observed=%llu two_output_states_observed=%zu "
        "canonical_states_observed=%zu member_hits_observed=%llu member_states_observed=%zu "
        "canonical_member_hits_observed=%llu canonical_member_states_observed=%zu "
        "first_two_output_guess=%s first_canonical_guess=%s first_member_guess=%s "
        "first_member_time_utc=%s first_member_elapsed_s=%s first_member_world_seed=%s "
        "summary_time_utc=%s harness_elapsed_s=%.6f filter_passes=%llu\n",
        (unsigned long long)out1, (unsigned long long)out2, threads,
        (unsigned long long)blocks, (unsigned long long)xb0, (unsigned long long)units,
        (unsigned long long)planned_batches, (unsigned long long)counted_batches,
        (unsigned long long)candidates_planned, (unsigned long long)candidates_processed,
        coverage_complete ? 1 : 0, full_cover_complete ? 1 : 0,
        full_cover_complete ? 1 : 0, seconds,
        seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
        evs.size(), (unsigned long long)canonical_hits,
        (unsigned long long)(evs.size() - canonical_hits), states.size(),
        canonical_states.size(), (unsigned long long)member_hits, member_states.size(),
        (unsigned long long)canonical_member_hits, canonical_member_states.size(),
        hex10_or_none(have_two, first_two).c_str(),
        hex10_or_none(have_canonical, first_canonical).c_str(),
        hex10_or_none(have_member, first_member).c_str(),
        first_member_utc.c_str(), first_member_elapsed.c_str(),
        hex16_or_none(have_member && first_member_seed != 0, first_member_seed).c_str(),
        summary_utc.c_str(), harness_elapsed,
        (unsigned long long)run.filter_passes.load(std::memory_order_relaxed));
    std::fflush(stdout);
#endif
    return 0;
}

// Lane-aware V/min helpers: V invariants include D=g2^g21^g28^o1[47], so
// raw low-9 guess bits are not a fixed type.  The corrected tables split the
// true invariant kernel into 9 lane + 16/15 block basis vectors.
static void make_lane_tables(const uint64_t l[9], simd lmask[40], uint64_t loff[512]) {
    alignas(64) uint64_t w[40][8] = {};
    for (int k = 0; k < 512; ++k) {
        uint64_t off = 0;
        for (int j = 0; j < 9; ++j) if ((k >> j) & 1) off ^= l[j];
        loff[k] = off;
        for (int i = 0; i < 40; ++i)
            if ((off >> i) & 1ULL) w[i][k >> 6] |= 1ULL << (k & 63);
    }
    for (int i = 0; i < 40; ++i) std::memcpy(&lmask[i], w[i], 64);
}

// Keyed dense permutation over [0,n) (same splitmix/cycle-walk design as the
// harness randomize kernel), used only for VM early-stop block ordering.
static inline uint64_t splitmix_next_skip(uint64_t& state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

struct BlockPermutation {
    uint64_t n = 0, mask = 0;
    uint64_t odd1 = 1, odd2 = 1, add1 = 0, add2 = 0;
    unsigned sr = 1, sl = 1;
    bool active = false;
    void init(uint64_t count, uint64_t seed) {
        n = count;
        active = n > 1;
        if (!active) return;
        unsigned w = 0;
        uint64_t power = 1;
        while (power < n) { power <<= 1; ++w; }
        mask = (1ULL << w) - 1;
        uint64_t st = seed ^ 0x6a09e667f3bcc909ULL ^ (uint64_t(w) << 40);
        odd1 = (splitmix_next_skip(st) | 1ULL) & mask;
        odd2 = (splitmix_next_skip(st) | 1ULL) & mask;
        add1 = splitmix_next_skip(st) & mask;
        add2 = splitmix_next_skip(st) & mask;
        sr = 1 + unsigned(w * 5u / 32u);
        sl = 1 + unsigned(w * 11u / 32u);
    }
    uint64_t apply(uint64_t i) const {
        if (!active) return 0;
        uint64_t x = i & mask;
        do {
            x = (x * odd1) & mask;
            x ^= (x >> sr) & mask;
            x ^= (x << sl) & mask;
            x = (x + add1) & mask;
            x = (x * odd2) & mask;
            x ^= (x >> sr) & mask;
            x ^= (x << sl) & mask;
            x = (x + add2) & mask;
        } while (x >= n);
        return x;
    }
};

[[gnu::flatten, gnu::noinline]]
static bool v_batch_out2_lane(uint64_t gbase, const simd lmask[40]) {
    simd S1_lo[64], S1_hi[64], S1_ca[64], S1_is[64], S1_cb[64];
    simd S2_lo[64], S2_hi[64], S2_ca[64], S2_is[64], S2_cb[64];
    simd guess_bits[64];
    for (int i = 0; i < 40; ++i)
        guess_bits[i] = lmask[i] ^ (simd(uint64_t{0}) - simd((gbase >> i) & 1ULL));
#include "a2_gen_block.inc"
    simd sum3[64], sum4[64];
    simd carry{};
    foreach([&]<size_t i> {
        simd a = S2_lo[i], b = S2_hi[i], c = carry;
        sum3[i] = a ^ b ^ c;
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<64>{});
    carry = simd{};
    simd alive2 = ~simd{};
    foreach([&]<size_t i> {
        simd a = sum3[(i + 47) & 63], b = S2_lo[i], c = carry;
        sum4[i] = a ^ b ^ c;
        alive2 &= ~(sum4[i] ^ G2_out[i]);
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<64>{});
    return stdx::reduce(alive2, std::bit_or<>{}) != 0;
}

#ifdef A2_LMASK_TABLE
// Compile-time lane masks for the fixed V / hybrid-VM / static-K affine share.
// The three covers currently have identical 9-vector lane bases.  Selecting
// these masks from a constant table replaces the old per-batch runtime table
// lookup and, crucially, leaves only 10 of the 40 masks nonzero: bits
// 0..8 and 28.  All other guess-bit masks are a broadcast of 0 or ~0.
struct ConstLaneMasks {
    alignas(64) uint64_t w[40][8]{};
};
static constexpr ConstLaneMasks make_const_lane_masks(const uint64_t l[9]) {
    ConstLaneMasks t;
    for (int k = 0; k < 512; ++k) {
        uint64_t off = 0;
        for (int j = 0; j < 9; ++j) if ((k >> j) & 1) off ^= l[j];
        for (int i = 0; i < 40; ++i)
            if ((off >> i) & 1ULL) t.w[i][k >> 6] |= 1ULL << (k & 63);
    }
    return t;
}
static constexpr ConstLaneMasks kLaneMasks = make_const_lane_masks(V_LBASIS);
static_assert([] {
    for (int i = 0; i < 9; ++i)
        if (V_LBASIS[i] != M_LBASIS[i] || V_LBASIS[i] != VP_LBASIS[i]) return false;
    return true;
}(), "compile-time lane masks require identical V/M/VP lane bases");

static inline simd simd_from_m512(__m512i v) {
    return std::bit_cast<simd>(v);
}
static inline bool simd_any_set(simd v) {
    const __m512i x = std::bit_cast<__m512i>(v);
    return _mm512_test_epi64_mask(x, x) != 0;
}

[[gnu::flatten, gnu::noinline]]
static bool v_batch_out2_lane_table(uint64_t gbase, const simd lm2[80]) {
    (void)lm2;  // masks are compile-time constants; kept for call-site compatibility
    simd S1_lo[64], S1_hi[64], S1_ca[64], S1_is[64], S1_cb[64];
    simd S2_lo[64], S2_hi[64], S2_ca[64], S2_is[64], S2_cb[64];
    simd guess_bits[64];
    // For bit i: ((int64_t)gbase << (63-i)) >> 63 is all-ones iff bit i is set.
    // Only the 10 nonzero lane masks need the constant XOR.
    const __m512i vg = _mm512_set1_epi64(static_cast<long long>(gbase));
    foreach([&]<size_t i> {
        const __m512i sg = _mm512_slli_epi64(vg, static_cast<int>(63 - i));
        const __m512i bm = _mm512_srai_epi64(sg, 63);
        if constexpr (i >= 9 && i != 28) {
            guess_bits[i] = simd_from_m512(bm);
        } else {
            const __m512i lm = _mm512_load_si512(kLaneMasks.w[i]);
            guess_bits[i] = simd_from_m512(_mm512_xor_si512(bm, lm));
        }
    }, std::make_index_sequence<40>{});
#include "a2_gen_block.inc"
    simd sum3[64];
    simd carry{};
    foreach([&]<size_t i> {
        simd a = S2_lo[i], b = S2_hi[i], c = carry;
        sum3[i] = a ^ b ^ c;
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<64>{});
    carry = simd{};
    simd alive2 = ~simd{};
    foreach([&]<size_t i> {
        simd a = sum3[(i + 47) & 63], b = S2_lo[i], c = carry;
        simd sum4i = a ^ b ^ c;
        alive2 &= ~(sum4i ^ G2_out[i]);
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<32>{});
    // Necessary-condition early exit: if all 512 lanes already mismatch target
    // out2 in bits 0..31, adding more AND terms can never revive a lane.  Only
    // ~7.9% of VM batches continue (measured bounded sample); all continuing
    // batches execute the original full 64-bit comparison below.  The separate
    // exact verifier remains authoritative for every surviving batch.
    if (!simd_any_set(alive2)) return false;
    foreach([&]<size_t i0> {
        constexpr size_t i = i0 + 32;
        simd a = sum3[(i + 47) & 63], b = S2_lo[i], c = carry;
        simd sum4i = a ^ b ^ c;
        alive2 &= ~(sum4i ^ G2_out[i]);
        carry = (a & b) ^ (c & (a ^ b));
    }, std::make_index_sequence<32>{});
    return stdx::reduce(alive2, std::bit_or<>{}) != 0;
}
#endif

[[gnu::flatten, gnu::noinline]]
static void v_verify_batch_lane(uint64_t gbase, const simd lmask[40],
                                const uint64_t loff[512], char tier,
                                uint64_t ordinal_base, Run& run) {
    simd S1_lo[64], S1_hi[64], S1_ca[64], S1_is[64], S1_cb[64];
    simd S2_lo[64], S2_hi[64], S2_ca[64], S2_is[64], S2_cb[64];
    simd guess_bits[64];
    for (int i = 0; i < 40; ++i)
        guess_bits[i] = lmask[i] ^ (simd(uint64_t{0}) - simd((gbase >> i) & 1ULL));
#include "a2_gen_block.inc"
    for (uint64_t j = 0; j < SIMD_BITS; ++j) {
        uint64_t lo = 0, hi = 0;
        for (int i = 0; i < 64; ++i) {
            lo |= (static_cast<uint64_t>(S1_lo[i][j / 64]) >> (j % 64) & 1ULL) << i;
            hi |= (static_cast<uint64_t>(S1_hi[i][j / 64]) >> (j % 64) & 1ULL) << i;
        }
        check_state(lo, hi, gbase ^ loff[j], tier, ordinal_base + j, run);
        if (run.stop.load(std::memory_order_acquire)) break;
    }
}

// V affine exact-G_i/LD cover, or hybrid min(V,H_C) cover.
// V is the universal exact identities + LD cover; hybrid uses H1 globally to
// anchor canonical guesses and H_C branch facts on H_C-selected cells.
static int run_v_cover(uint64_t out1, uint64_t out2, int threads, bool no_events,
                       uint64_t blocks, uint64_t xb0, bool hybrid,
                       bool early_stop = false, uint64_t early_seed = 0,
                       uint64_t early_block_batches = 0, bool third_membership = false,
                       uint64_t third_target = 0, bool k_cover = false) {
    const bool wide = hybrid || k_cover;
    const uint64_t MAX_BLOCKS = wide ? (1ULL << 15) : (1ULL << 16);
    if (blocks == 0 || blocks > MAX_BLOCKS || xb0 > MAX_BLOCKS - blocks) {
        std::fprintf(stderr, "%s_CONFIG_ERROR: invalid blocks/xb0 window\n",
                     k_cover ? "K" : (hybrid ? "VM" : "V"));
        return 2;
    }
    if (early_stop && k_cover) {
        std::fprintf(stderr, "K_CONFIG_ERROR: early-stop is not implemented for static K\n");
        return 2;
    }
    if (early_stop && !hybrid) {
        std::fprintf(stderr, "V_CONFIG_ERROR: early-stop is implemented only for VM hybrid\n");
        return 2;
    }
    const int NT = wide ? 64 : 32;
    const int XBITS = wide ? 15 : 16;
    const uint64_t* base = k_cover ? VP_BASE : (hybrid ? M_BASE : V_BASE);
    const uint64_t* basis = k_cover ? VP_HBASIS : (hybrid ? M_HBASIS : V_HBASIS);
    const uint32_t* off = k_cover ? VP_OFF : (hybrid ? M_OFF : V_OFF);
    const uint64_t* delta = k_cover ? VP_DELTA : (hybrid ? M_DELTA : V_DELTA);
    const uint32_t* sizes = k_cover ? VP_SIZE : (hybrid ? M_SIZE : V_SIZE);
    // Per-fixed-output constants: V uses mask bits (C<<2)|(D<<4); hybrid
    // min uses (C<<3)|(D<<5) with C=o1[30], D=o1[47].  Do not use the header's
    // fixture constants for arbitrary target outputs.
    const uint64_t cbit = (out1 >> 30) & 1ULL;
    const uint64_t dbit = (out1 >> 47) & 1ULL;
    const uint32_t runtime_mask = wide
        ? static_cast<uint32_t>((cbit << 3) | (dbit << 5))
        : static_cast<uint32_t>((cbit << 2) | (dbit << 4));
    if (k_cover || hybrid) {
        // f = 2 for the static K cover, 1 for the VM hybrid cover.
        bedrockPerf("kernel_start", blocks, xb0, runtime_mask, early_stop ? 1 : 0,
                    threads, k_cover ? 2 : 1);
    }
#ifdef BEDROCKSEED_NATIVE_DEBUG
    const char* pref = k_cover ? "K" : (hybrid ? "VM" : "V");
    const char* mode = k_cover ? "K_STATIC_CONDITIONAL_V" :
                       (early_stop ? "VM_HYBRID_MIN_V_HC_EARLY_STOP" :
                        (hybrid ? "VM_HYBRID_MIN_V_HC" : "V_AFFINE_EXACT_GI_LD"));
#endif
    const char tier = k_cover ? 'k' : (hybrid ? 'm' : 'v');
    mark_process_start();
#ifdef _OPENMP
    omp_set_dynamic(0);
    omp_set_num_threads(threads);
#endif
    g_out1 = out1;
    g_out2 = out2;
    foreach([&]<size_t i> {
        G1_out[i] = ((out1 >> i) & 1ULL) ? ~simd{} : simd{};
        G2_out[i] = ((out2 >> i) & 1ULL) ? ~simd{} : simd{};
    }, std::make_index_sequence<64>{});
    alignas(64) simd lmask[40];
    uint64_t loff[512];
    make_lane_tables(k_cover ? VP_LBASIS : (hybrid ? M_LBASIS : V_LBASIS), lmask, loff);
#ifdef A2_LMASK_TABLE
    alignas(64) simd lm2[80];
    for (int i = 0; i < 40; ++i) {
        lm2[i] = lmask[i];
        lm2[40 + i] = ~lmask[i];
    }
#endif

    uint64_t cover_sum = 0;
    for (int t = 0; t < NT; ++t) cover_sum += sizes[t];
    const uint64_t units = blocks * static_cast<uint64_t>(NT);
    const uint64_t planned_batches = blocks * cover_sum;
    [[maybe_unused]] const uint64_t candidates_planned = planned_batches * SIMD_BITS;
    Run run;
    run.no_events = no_events;
    run.early_stop = early_stop;
    run.third_membership = third_membership;
    run.third_target = third_target;
    [[maybe_unused]] const bool full_cover = (blocks == MAX_BLOCKS && xb0 == 0);
    uint64_t block_batches = 0;
    if (early_stop) {
        if (early_block_batches == 0) early_block_batches = 4;
        block_batches = std::min<uint64_t>(early_block_batches, planned_batches);
    }
#ifdef BEDROCKSEED_NATIVE_DEBUG
    std::printf("%s_SKIP_BEGIN mode=%s out1=0x%016llx out2=0x%016llx threads=%d "
                "blocks_per_type=%llu xb0=0x%llx units=%llu candidates_planned=%llu "
                "runtime_const_mask=%u full_cover=%d early_stop=%d early_seed=0x%llx "
                "early_block_batches=%llu third_membership=%d\n",
                pref, mode, (unsigned long long)out1, (unsigned long long)out2, threads,
                (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, (unsigned long long)candidates_planned,
                runtime_mask, full_cover ? 1 : 0, early_stop ? 1 : 0,
                (unsigned long long)early_seed, (unsigned long long)block_batches,
                third_membership ? 1 : 0);
    std::fflush(stdout);
#endif

    const auto t0 = Clock::now();
    uint64_t counted_batches = 0;
    if (!early_stop) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static,1) reduction(+:counted_batches) num_threads(threads)
#endif
        for (uint64_t idx = 0; idx < units; ++idx) {
            const int t = static_cast<int>(idx / blocks);
            const uint64_t xb = xb0 + (idx % blocks);
            uint64_t u = base[t ^ static_cast<int>(runtime_mask)];
            for (int j = 0; j < XBITS; ++j)
                if ((xb >> j) & 1ULL) u ^= basis[j];
            const uint32_t off0 = off[t], off1 = off[t + 1];
            for (uint32_t k = off0; k < off1; ++k) {
                ++counted_batches;
                const uint64_t gb = u ^ delta[k];
#ifdef A2_LMASK_TABLE
                if (v_batch_out2_lane_table(gb, lm2)) {
#else
                if (v_batch_out2_lane(gb, lmask)) {
#endif
                    run.filter_passes.fetch_add(1, std::memory_order_relaxed);
                    v_verify_batch_lane(gb, lmask, loff, tier,
                                        idx * 1024ULL + k, run);
                }
            }
        }
    } else {
        // Early stop: permute fixed-size blocks of consecutive 512-lane batch
        // ranks (default 4 batches; < the k-gap 8 between a state's two seed
        // hits here, so the two marked batches occupy distinct blocks).  Decode
        // batch ranks through 64-entry per-type prefix sums and a 6-step binary
        // search once per block; keep natural order inside each block.
        uint64_t type_prefix[65];
        type_prefix[0] = 0;
        for (int t = 0; t < NT; ++t)
            type_prefix[t + 1] = type_prefix[t] + blocks * static_cast<uint64_t>(sizes[t]);
        const uint64_t nblocks = (planned_batches + block_batches - 1) / block_batches;
        BlockPermutation perm;
        perm.init(nblocks, early_seed);
        std::atomic<uint64_t> next_ord{0}, counted_atomic{0};
        constexpr uint64_t FETCH_BLOCKS = 256;
#ifdef _OPENMP
#pragma omp parallel num_threads(threads)
#endif
        {
            uint64_t local_batches = 0;
            for (;;) {
                if (run.stop.load(std::memory_order_acquire)) break;
                const uint64_t ob0 = next_ord.fetch_add(FETCH_BLOCKS, std::memory_order_relaxed);
                if (ob0 >= nblocks) break;
                const uint64_t ob1 = std::min(nblocks, ob0 + FETCH_BLOCKS);
                for (uint64_t pb = ob0; pb < ob1; ++pb) {
                    if (run.stop.load(std::memory_order_acquire)) break;
                    const uint64_t ab = perm.apply(pb);
                    const uint64_t p_start = ab * block_batches;
                    const uint64_t p_end = std::min(planned_batches, p_start + block_batches);
                    // Locate the type of p_start using the 64-entry prefix sums.
                    int lo = 0, hi = NT - 1;
                    while (lo < hi) {
                        const int mid = (lo + hi) >> 1;
                        if (p_start < type_prefix[mid + 1]) hi = mid;
                        else lo = mid + 1;
                    }
                    int t = lo;
                    const uint64_t local = p_start - type_prefix[t];
                    uint64_t xb_idx = local / sizes[t];
                    uint32_t k_local = static_cast<uint32_t>(local % sizes[t]);
                    uint32_t s_t = sizes[t];
                    uint64_t u = 0;
                    bool need_u = true;
                    for (uint64_t p = p_start; p < p_end; ++p) {
                        if (run.stop.load(std::memory_order_acquire)) break;
                        if (need_u) {
                            s_t = sizes[t];
                            const uint64_t xb = xb0 + xb_idx;
                            u = base[t ^ static_cast<int>(runtime_mask)];
                            for (int j = 0; j < XBITS; ++j)
                                if ((xb >> j) & 1ULL) u ^= basis[j];
                            need_u = false;
                        }
                        ++local_batches;
                        const uint64_t gb = u ^ delta[off[t] + k_local];
#ifdef A2_LMASK_TABLE
                        if (v_batch_out2_lane_table(gb, lm2)) {
#else
                        if (v_batch_out2_lane(gb, lmask)) {
#endif
                            run.filter_passes.fetch_add(1, std::memory_order_relaxed);
                            v_verify_batch_lane(gb, lmask, loff, tier,
                                                p * SIMD_BITS, run);
                        }
                        if (++k_local == s_t) {
                            k_local = 0;
                            ++xb_idx;
                            if (xb_idx == blocks) {
                                xb_idx = 0;
                                ++t;
                                if (t >= NT) break;
                            }
                            need_u = true;
                        }
                    }
                }
            }
            counted_atomic.fetch_add(local_batches, std::memory_order_relaxed);
        }
        counted_batches = counted_atomic.load(std::memory_order_relaxed);
    }
    const double seconds = std::chrono::duration<double>(Clock::now() - t0).count();
    const bool coverage_complete = counted_batches == planned_batches;
#ifdef BEDROCKSEED_NATIVE_DEBUG
    const uint64_t candidates_processed = counted_batches * SIMD_BITS;
    const bool full_cover_complete = full_cover && coverage_complete;
    std::printf("%s_SKIP_STATS blocks_per_type=%llu xb0=0x%llx units=%llu "
                "runtime_const_mask=%u planned_batches=%llu counted_batches=%llu "
                "candidates_planned=%llu candidates_processed=%llu seconds=%.9f "
                "candidates_per_second=%.3f filter_passes=%llu events=%zu\n",
                pref, (unsigned long long)blocks, (unsigned long long)xb0,
                (unsigned long long)units, runtime_mask,
                (unsigned long long)planned_batches, (unsigned long long)counted_batches,
                (unsigned long long)candidates_planned,
                (unsigned long long)candidates_processed, seconds,
                seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
                (unsigned long long)run.filter_passes.load(std::memory_order_relaxed),
                run.events.size());
    std::fflush(stdout);
#endif
    if (k_cover || hybrid) {
        bedrockPerf("kernel_stats", counted_batches, planned_batches,
                    run.filter_passes.load(std::memory_order_relaxed),
                    (uint64_t)run.events.size(),
                    (uint64_t)(seconds * 1000000.0),
                    coverage_complete ? 1 : 0);
    }

#ifdef BEDROCKSEED_NATIVE_DEBUG
    const std::vector<Event>& evs = run.events;
    std::set<std::pair<uint64_t, uint64_t>> states, canonical_states;
    std::set<std::pair<uint64_t, uint64_t>> member_states, canonical_member_states;
    uint64_t canonical_hits = 0, member_hits = 0, canonical_member_hits = 0;
    bool have_two = false, have_canonical = false, have_member = false;
    uint64_t first_two = 0, first_canonical = 0, first_member = 0, first_member_seed = 0;
    std::string first_member_utc = "none", first_member_elapsed = "none";
    for (const Event& e : evs) {
        states.insert({e.lo, e.hi});
        if (!have_two) { have_two = true; first_two = e.guess; }
        if (e.canonical) {
            ++canonical_hits;
            canonical_states.insert({e.lo, e.hi});
            if (!have_canonical) { have_canonical = true; first_canonical = e.guess; }
        }
        if (e.member) {
            ++member_hits;
            member_states.insert({e.lo, e.hi});
            if (!have_member) {
                have_member = true;
                first_member = e.guess;
                first_member_utc = e.time_utc;
                char b[32];
                std::snprintf(b, sizeof(b), "%.6f", e.time_elapsed_s);
                first_member_elapsed = b;
                first_member_seed = e.world_seed;
            }
            if (e.canonical) {
                ++canonical_member_hits;
                canonical_member_states.insert({e.lo, e.hi});
            }
        }
    }
    const std::string summary_utc = utc_now_iso8601();
    const double harness_elapsed = elapsed_seconds();
    std::printf(
        "%s_SKIP_SUMMARY mode=%s out1=0x%016llx out2=0x%016llx threads=%d "
        "blocks_per_type=%llu xb0=0x%llx units=%llu runtime_const_mask=%u "
        "planned_batches=%llu counted_batches=%llu candidates_planned=%llu "
        "candidates_processed=%llu coverage_complete=%d full_cover_complete=%d "
        "all_hit_enumeration_complete=0 canonical_enumeration_complete=%d "
        "elapsed_seconds=%.9f candidates_per_second=%.3f two_output_hits_observed=%zu "
        "canonical_hits_observed=%llu noncanonical_hits_observed=%llu "
        "two_output_states_observed=%zu canonical_states_observed=%zu "
        "member_hits_observed=%llu member_states_observed=%zu "
        "canonical_member_hits_observed=%llu canonical_member_states_observed=%zu "
        "first_two_output_guess=%s first_canonical_guess=%s first_member_guess=%s "
        "first_member_time_utc=%s first_member_elapsed_s=%s first_member_world_seed=%s "
        "summary_time_utc=%s harness_elapsed_s=%.6f filter_passes=%llu "
        "early_stop=%d early_seed=0x%llx early_block_batches=%llu "
        "early_stop_triggered=%d third_membership=%d\n",
        pref, mode, (unsigned long long)out1, (unsigned long long)out2, threads,
        (unsigned long long)blocks, (unsigned long long)xb0, (unsigned long long)units,
        runtime_mask, (unsigned long long)planned_batches,
        (unsigned long long)counted_batches, (unsigned long long)candidates_planned,
        (unsigned long long)candidates_processed, coverage_complete ? 1 : 0,
        full_cover_complete ? 1 : 0, full_cover_complete ? 1 : 0, seconds,
        seconds > 0.0 ? double(candidates_processed) / seconds : 0.0,
        evs.size(), (unsigned long long)canonical_hits,
        (unsigned long long)(evs.size() - canonical_hits), states.size(),
        canonical_states.size(), (unsigned long long)member_hits, member_states.size(),
        (unsigned long long)canonical_member_hits, canonical_member_states.size(),
        hex10_or_none(have_two, first_two).c_str(),
        hex10_or_none(have_canonical, first_canonical).c_str(),
        hex10_or_none(have_member, first_member).c_str(),
        first_member_utc.c_str(), first_member_elapsed.c_str(),
        hex16_or_none(have_member && first_member_seed != 0, first_member_seed).c_str(),
        summary_utc.c_str(), harness_elapsed,
        (unsigned long long)run.filter_passes.load(std::memory_order_relaxed),
        early_stop ? 1 : 0, (unsigned long long)early_seed,
        (unsigned long long)block_batches,
        run.stop.load(std::memory_order_acquire) ? 1 : 0,
        third_membership ? 1 : 0);
    std::fflush(stdout);
#endif
    return 0;
}

} // namespace a2skip

extern "C" void a2_skip_mark_process_start() {
    a2skip::mark_process_start();
}

extern "C" int a2_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                           uint64_t a_start, uint64_t a_count,
                           uint64_t r_start, uint64_t r_count) {
    return a2skip::run_a2(out1, out2, threads, no_events != 0,
                          a_start, a_count, r_start, r_count);
}

extern "C" int hq_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                           uint64_t blocks, uint64_t xb0) {
    return a2skip::run_hq(out1, out2, threads, no_events != 0, blocks, xb0);
}

extern "C" int hc_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                           uint64_t blocks, uint64_t xb0) {
    return a2skip::run_hc(out1, out2, threads, no_events != 0, blocks, xb0);
}

extern "C" int v_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                          uint64_t blocks, uint64_t xb0, int hybrid) {
    return a2skip::run_v_cover(out1, out2, threads, no_events != 0,
                               blocks, xb0, hybrid != 0);
}

extern "C" int vm_early_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                                 uint64_t blocks, uint64_t xb0, uint64_t seed,
                                 uint64_t block_batches, int use_third,
                                 uint64_t third_target) {
    return a2skip::run_v_cover(out1, out2, threads, no_events != 0,
                               blocks, xb0, true, true, seed, block_batches,
                               use_third != 0, third_target);
}

extern "C" int k_skip_run(uint64_t out1, uint64_t out2, int threads, int no_events,
                          uint64_t blocks, uint64_t xb0) {
    return a2skip::run_v_cover(out1, out2, threads, no_events != 0,
                               blocks, xb0, true, false, 0, 0, false, 0, true);
}

#if defined(_WIN32)
#define BEDROCK_EXPORT extern "C" __declspec(dllexport)
#else
#define BEDROCK_EXPORT extern "C" __attribute__((visibility("default")))
#endif

// Entry point: full static K cover (blocks_per_type=32768, xb0=0), compiled with
// A2_LMASK_TABLE. Audited production path of opt-harness binary e8e9aef3...c1aff97.
BEDROCK_EXPORT void bedrock_k_skip_crack(uint64_t out1, uint64_t out2, int threads) {
    const uint64_t blocks = 1ULL << 15;
    int rc = a2skip::run_v_cover(out1, out2, threads, false, blocks, 0, true,
                                 false, 0, 0, false, 0, true);
    bedrockPerf("kernel_end", (uint64_t)(rc < 0 ? -rc : rc), out1, out2);
}

// Entry point: full hybrid min(V,H_C) cover (VM_SKIP, blocks=32768, xb0=0),
// compiled with A2_LMASK_TABLE. The earlier audited production path (binary 3952d1b4...).
// early_stop is the optional block-randomized true-verified VM early stop (default off).
BEDROCK_EXPORT void bedrock_vm_skip_crack(uint64_t out1, uint64_t out2, int threads, int early_stop) {
    const uint64_t blocks = 1ULL << 15;
    int rc = a2skip::run_v_cover(out1, out2, threads, false, blocks, 0, true,
                                 early_stop != 0, 0, 0, false, 0);
    bedrockPerf("kernel_end", (uint64_t)(rc < 0 ? -rc : rc), out1, out2);
}

// Bounded-window test entry point (not used by the mod production path): exercises
// the exact same run_v_cover call on a small blocks/xb0 window for standalone verification.
BEDROCK_EXPORT void bedrock_opt_window_crack(uint64_t out1, uint64_t out2, int threads,
                                             uint64_t blocks, uint64_t xb0, int kernel_mode) {
    int rc = a2skip::run_v_cover(out1, out2, threads, false, blocks, xb0, true,
                                 false, 0, 0, false, 0, kernel_mode == 1);
    bedrockPerf("kernel_end", (uint64_t)(rc < 0 ? -rc : rc), out1, out2);
}
