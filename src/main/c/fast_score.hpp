// Ready-to-integrate, exact, class-segmented beam scorer with AVX-512 / AVX2 / scalar paths.
//
// Integration (see reports/opt-beam.md):
//   compile this TU with:  g++ -std=c++20 -O3 -fopenmp -mavx2   (do NOT pass -mavx512f globally)
//   or MSVC: /O2 /openmp /arch:AVX2 (the AVX-512 path needs GCC/Clang target attributes;
//   for MSVC keep the AVX2 path only).
//
// The xvs vector is the existing vector<tuple<uint64_t,double,bool>>; build() converts
// the float-derived threshold p to the exact integer thr = ceil(p * 2^24).  For every
// float p in (0,1) and integer top24:  double(float(top24*2^-24)) < p  <=>  top24 < thr.
//
// ISA split: the AVX2/AVX-512 code (including <immintrin.h>) is compiled only when
// the build defines BEDROCKSEED_X86_ISA_OBJECTS on x86-64 GCC/Clang, i.e. when the
// ISA-specific xsinv objects are linked too. Every other build (non-x86, arm64,
// macOS universal, x86-64 baseline-only) gets the scalar scorers only.
#pragma once

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#if defined(BEDROCKSEED_X86_ISA_OBJECTS)
#if !(defined(__x86_64__) || defined(_M_X64)) || !(defined(__GNUC__) || defined(__clang__))
#error "BEDROCKSEED_X86_ISA_OBJECTS requires an x86-64 GCC/Clang target"
#endif
#define BEDROCKSEED_FASTSCORE_X86 1
#include <immintrin.h>
#endif
#include <map>
#ifdef _OPENMP
#include <omp.h>
#endif
#include <tuple>
#include <utility>
#include <vector>

namespace fastscore {

struct Seg {
    uint64_t thr40;   // thr << 40
    uint32_t thr;     // ceil(p * 2^24)
    uint8_t ret;
    size_t begin, end;
};

struct Set {
    size_t n = 0;
    std::vector<uint64_t> xv;   // items concatenated by (threshold,label) class
    std::vector<Seg> segs;
    bool empty() const { return n == 0; }
};

inline Set build(const std::vector<std::tuple<uint64_t, double, bool>>& xvs) {
    Set s;
    s.n = xvs.size();
    if (!s.n) return s;
    std::map<std::pair<uint32_t, uint8_t>, std::vector<uint64_t>> groups;
    for (const auto& t : xvs) {
        uint32_t thr = static_cast<uint32_t>(std::ceil(std::get<1>(t) * 16777216.0));
        uint8_t ret = std::get<2>(t) ? 1 : 0;
        groups[{thr, ret}].push_back(std::get<0>(t));
    }
    s.xv.reserve(s.n);
    for (auto& kv : groups) {
        Seg seg;
        seg.thr = kv.first.first;
        seg.thr40 = uint64_t(seg.thr) << 40;
        seg.ret = kv.first.second;
        seg.begin = s.xv.size();
        s.xv.insert(s.xv.end(), kv.second.begin(), kv.second.end());
        seg.end = s.xv.size();
        s.segs.push_back(seg);
    }
    return s;
}

// ---------------------------------------------------------------- scalar fallback
inline void score_scalar(const Set& s, const uint64_t* sl, const uint64_t* sh,
                         size_t nc, int64_t* out) {
#pragma omp parallel for schedule(static)
    for (size_t c = 0; c < nc; ++c) {
        int64_t acc = 0;
        const uint64_t lo = sl[c], hi = sh[c];
        for (const Seg& seg : s.segs) {
            const uint64_t* xvp = s.xv.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            if (seg.ret == 0) {
                for (size_t i = 0; i < sn; ++i) {
                    const uint64_t a = lo ^ xvp[i];
                    const uint64_t p = ((a + hi) << 17 | (a + hi) >> 47) + a;
                    acc += (p < seg.thr40);
                }
            } else {
                for (size_t i = 0; i < sn; ++i) {
                    const uint64_t a = lo ^ xvp[i];
                    const uint64_t p = ((a + hi) << 17 | (a + hi) >> 47) + a;
                    acc += (p >= seg.thr40);
                }
            }
        }
        out[c] = acc;
    }
}

#ifdef BEDROCKSEED_FASTSCORE_X86
// ---------------------------------------------------------------- AVX2 (4 candidates/vector)
__attribute__((target("avx2")))
inline void score_avx2_u4(const Set& s, const uint64_t* slp, const uint64_t* shp,
                          size_t nc, int64_t* scorep) {
    constexpr int UNROLL = 4, STEP = 16;
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < nc; base += STEP) {
        __m256i sl[UNROLL], sh[UNROLL], score[UNROLL];
        for (int g = 0; g < UNROLL; ++g) {
            sl[g] = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(slp + base + g * 4));
            sh[g] = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(shp + base + g * 4));
            score[g] = _mm256_setzero_si256();
        }
        for (const Seg& seg : s.segs) {
            const uint64_t* __restrict xvp = s.xv.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            const __m256i cmpv = _mm256_set1_epi64x(
                static_cast<long long>(seg.ret == 0 ? seg.thr : seg.thr - 1));
            for (size_t i = 0; i < sn; ++i) {
                const __m256i xv = _mm256_set1_epi64x(static_cast<long long>(xvp[i]));
                for (int g = 0; g < UNROLL; ++g) {
                    const __m256i a = _mm256_xor_si256(sl[g], xv);
                    const __m256i sum = _mm256_add_epi64(a, sh[g]);
                    const __m256i rot = _mm256_or_si256(
                        _mm256_slli_epi64(sum, 17), _mm256_srli_epi64(sum, 47));
                    const __m256i out = _mm256_add_epi64(rot, a);
                    const __m256i top = _mm256_srli_epi64(out, 40);
                    const __m256i m = (seg.ret == 0) ? _mm256_cmpgt_epi64(cmpv, top)
                                                     : _mm256_cmpgt_epi64(top, cmpv);
                    score[g] = _mm256_sub_epi64(score[g], m); // all-ones mask == -1
                }
            }
        }
        for (int g = 0; g < UNROLL; ++g)
            _mm256_storeu_si256(reinterpret_cast<__m256i*>(scorep + base + g * 4), score[g]);
    }
}

#if defined(__GNUC__) || defined(__clang__)
// ---------------------------------------------------------------- AVX-512 (8 candidates/vector)
__attribute__((target("avx512f")))
inline void score_avx512_u4(const Set& s, const uint64_t* slp, const uint64_t* shp,
                            size_t nc, int64_t* scorep) {
    constexpr int UNROLL = 4, STEP = 32;
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < nc; base += STEP) {
        __m512i sl[UNROLL], sh[UNROLL], score[UNROLL];
        for (int g = 0; g < UNROLL; ++g) {
            sl[g] = _mm512_loadu_si512(slp + base + g * 8);
            sh[g] = _mm512_loadu_si512(shp + base + g * 8);
            score[g] = _mm512_setzero_si512();
        }
        const __m512i ones = _mm512_set1_epi64(1);
        for (const Seg& seg : s.segs) {
            const uint64_t* __restrict xvp = s.xv.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            const __m512i thrv = _mm512_set1_epi64(static_cast<long long>(seg.thr40));
            if (seg.ret == 0) {
                for (size_t i = 0; i < sn; ++i) {
                    const __m512i xv = _mm512_set1_epi64(static_cast<long long>(xvp[i]));
                    for (int g = 0; g < UNROLL; ++g) {
                        const __m512i a = _mm512_xor_si512(sl[g], xv);
                        const __m512i sum = _mm512_add_epi64(a, sh[g]);
                        const __m512i rot = _mm512_rol_epi64(sum, 17);
                        const __m512i out = _mm512_add_epi64(rot, a);
                        const __mmask8 m = _mm512_cmp_epu64_mask(out, thrv, _MM_CMPINT_LT);
                        score[g] = _mm512_mask_add_epi64(score[g], m, score[g], ones);
                    }
                }
            } else {
                for (size_t i = 0; i < sn; ++i) {
                    const __m512i xv = _mm512_set1_epi64(static_cast<long long>(xvp[i]));
                    for (int g = 0; g < UNROLL; ++g) {
                        const __m512i a = _mm512_xor_si512(sl[g], xv);
                        const __m512i sum = _mm512_add_epi64(a, sh[g]);
                        const __m512i rot = _mm512_rol_epi64(sum, 17);
                        const __m512i out = _mm512_add_epi64(rot, a);
                        const __mmask8 m = _mm512_cmp_epu64_mask(out, thrv, _MM_CMPINT_NLT);
                        score[g] = _mm512_mask_add_epi64(score[g], m, score[g], ones);
                    }
                }
            }
        }
        for (int g = 0; g < UNROLL; ++g)
            _mm512_storeu_si512(scorep + base + g * 8, score[g]);
    }
}
#endif
#endif // BEDROCKSEED_FASTSCORE_X86

// Runtime dispatch.  `scores` is resized to nc.  Arrays are padded internally to the
// vector block (<=31/15 dummy lanes), so any candidate count works.
inline void score(const Set& s, const std::vector<uint64_t>& sl,
                  const std::vector<uint64_t>& sh, std::vector<int64_t>& scores) {
    const size_t nc = sl.size();
    if (s.n == 0 || nc == 0) { scores.assign(nc, 0); return; }
#ifdef BEDROCKSEED_FASTSCORE_X86
    static const int isa = [] {
        if (__builtin_cpu_supports("avx512f")) return 2;
        if (__builtin_cpu_supports("avx2")) return 1;
        return 0;
    }();
    if (isa == 2) {
        const size_t np = (nc + 31) / 32 * 32;
        std::vector<uint64_t> a(np, 0), b(np, 0);
        std::copy(sl.begin(), sl.end(), a.begin());
        std::copy(sh.begin(), sh.end(), b.begin());
        scores.resize(np);
        score_avx512_u4(s, a.data(), b.data(), np, scores.data());
        scores.resize(nc);
    } else if (isa == 1) {
        const size_t np = (nc + 15) / 16 * 16;
        std::vector<uint64_t> a(np, 0), b(np, 0);
        std::copy(sl.begin(), sl.end(), a.begin());
        std::copy(sh.begin(), sh.end(), b.begin());
        scores.resize(np);
        score_avx2_u4(s, a.data(), b.data(), np, scores.data());
        scores.resize(nc);
    } else
#endif
    {
        scores.resize(nc);
        score_scalar(s, sl.data(), sh.data(), nc, scores.data());
    }
}

// ---------------------------------------------------------------- generalized modes 4/5
// get<ITER>(seedlo, seedhi, xv, p) applies ITER xoshiro steps to (xv, 0) giving (x0, x1),
// then out = rol((seedlo^x0) + (seedhi^x1), 17) + (seedlo^x0).  The class kernel is the
// same ARX form as get<0> with an extra XOR of x1 into the high seed and a class-constant
// mismatch weight (mode 5: 50 for ret=1, else 1).
struct SetG {
    size_t n = 0;
    std::vector<uint64_t> x0, x1;
    std::vector<Seg> segs;
    bool empty() const { return n == 0; }
};

inline void xoshiro_step_pair(uint64_t& s0, uint64_t& s1) {
    const uint64_t s12 = s0 ^ s1;
    s0 = std::rotl(s0, 49) ^ s12 ^ (s12 << 21);
    s1 = std::rotl(s12, 28);
}

inline SetG buildG(const std::vector<std::tuple<uint64_t, double, bool>>& xvs, int iter) {
    SetG s;
    s.n = xvs.size();
    if (!s.n) return s;
    std::map<std::pair<uint32_t, uint8_t>, std::vector<std::pair<uint64_t, uint64_t>>> groups;
    for (const auto& t : xvs) {
        uint32_t thr = static_cast<uint32_t>(std::ceil(std::get<1>(t) * 16777216.0));
        uint8_t ret = std::get<2>(t) ? 1 : 0;
        uint64_t a = std::get<0>(t), b = 0;
        for (int i = 0; i < iter; ++i) xoshiro_step_pair(a, b);
        groups[{thr, ret}].push_back({a, b});
    }
    s.x0.reserve(s.n);
    s.x1.reserve(s.n);
    for (auto& kv : groups) {
        Seg seg;
        seg.thr = kv.first.first;
        seg.thr40 = uint64_t(seg.thr) << 40;
        seg.ret = kv.first.second;
        seg.begin = s.x0.size();
        for (const auto& p : kv.second) {
            s.x0.push_back(p.first);
            s.x1.push_back(p.second);
        }
        seg.end = s.x0.size();
        s.segs.push_back(seg);
    }
    return s;
}

inline void score_g_scalar(const SetG& s, const uint64_t* sl, const uint64_t* sh,
                           size_t nc, int64_t* out, int weighted) {
#pragma omp parallel for schedule(static)
    for (size_t c = 0; c < nc; ++c) {
        int64_t acc = 0;
        const uint64_t lo = sl[c], hi = sh[c];
        for (const Seg& seg : s.segs) {
            const uint64_t* x0p = s.x0.data() + seg.begin;
            const uint64_t* x1p = s.x1.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            const int64_t w = (weighted && seg.ret) ? 50 : 1;
            const uint64_t thr40 = uint64_t(seg.thr) << 40;
            for (size_t i = 0; i < sn; ++i) {
                const uint64_t a = lo ^ x0p[i];
                const uint64_t b = hi ^ x1p[i];
                const uint64_t o = std::rotl(a + b, 17) + a;
                const bool pred = o < thr40;
                if (pred != static_cast<bool>(seg.ret)) acc += w;
            }
        }
        out[c] = acc;
    }
}

#ifdef BEDROCKSEED_FASTSCORE_X86
__attribute__((target("avx2")))
inline void score_g_avx2_u4(const SetG& s, const uint64_t* slp, const uint64_t* shp,
                            size_t nc, int64_t* scorep, int weighted) {
    constexpr int UNROLL = 4, STEP = 16;
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < nc; base += STEP) {
        __m256i sl[UNROLL], sh[UNROLL], score[UNROLL];
        for (int g = 0; g < UNROLL; ++g) {
            sl[g] = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(slp + base + g * 4));
            sh[g] = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(shp + base + g * 4));
            score[g] = _mm256_setzero_si256();
        }
        for (const Seg& seg : s.segs) {
            const uint64_t* __restrict x0p = s.x0.data() + seg.begin;
            const uint64_t* __restrict x1p = s.x1.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            const __m256i cmpv = _mm256_set1_epi64x(
                static_cast<long long>(seg.ret == 0 ? seg.thr : seg.thr - 1));
            const __m256i wv = _mm256_set1_epi64x((weighted && seg.ret) ? 50 : 1);
            for (size_t i = 0; i < sn; ++i) {
                const __m256i x0 = _mm256_set1_epi64x(static_cast<long long>(x0p[i]));
                const __m256i x1 = _mm256_set1_epi64x(static_cast<long long>(x1p[i]));
                for (int g = 0; g < UNROLL; ++g) {
                    const __m256i a = _mm256_xor_si256(sl[g], x0);
                    const __m256i b = _mm256_xor_si256(sh[g], x1);
                    const __m256i sum = _mm256_add_epi64(a, b);
                    const __m256i rot = _mm256_or_si256(
                        _mm256_slli_epi64(sum, 17), _mm256_srli_epi64(sum, 47));
                    const __m256i out = _mm256_add_epi64(rot, a);
                    const __m256i top = _mm256_srli_epi64(out, 40);
                    const __m256i m = (seg.ret == 0) ? _mm256_cmpgt_epi64(cmpv, top)
                                                     : _mm256_cmpgt_epi64(top, cmpv);
                    score[g] = _mm256_add_epi64(score[g], _mm256_and_si256(m, wv));
                }
            }
        }
        for (int g = 0; g < UNROLL; ++g)
            _mm256_storeu_si256(reinterpret_cast<__m256i*>(scorep + base + g * 4), score[g]);
    }
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((target("avx512f")))
inline void score_g_avx512_u4(const SetG& s, const uint64_t* slp, const uint64_t* shp,
                              size_t nc, int64_t* scorep, int weighted) {
    constexpr int UNROLL = 4, STEP = 32;
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < nc; base += STEP) {
        __m512i sl[UNROLL], sh[UNROLL], score[UNROLL];
        for (int g = 0; g < UNROLL; ++g) {
            sl[g] = _mm512_loadu_si512(slp + base + g * 8);
            sh[g] = _mm512_loadu_si512(shp + base + g * 8);
            score[g] = _mm512_setzero_si512();
        }
        for (const Seg& seg : s.segs) {
            const uint64_t* __restrict x0p = s.x0.data() + seg.begin;
            const uint64_t* __restrict x1p = s.x1.data() + seg.begin;
            const size_t sn = seg.end - seg.begin;
            const __m512i thrv = _mm512_set1_epi64(static_cast<long long>(seg.thr40));
            const __m512i wv = _mm512_set1_epi64((weighted && seg.ret) ? 50 : 1);
            if (seg.ret == 0) {
                for (size_t i = 0; i < sn; ++i) {
                    const __m512i x0 = _mm512_set1_epi64(static_cast<long long>(x0p[i]));
                    const __m512i x1 = _mm512_set1_epi64(static_cast<long long>(x1p[i]));
                    for (int g = 0; g < UNROLL; ++g) {
                        const __m512i a = _mm512_xor_si512(sl[g], x0);
                        const __m512i b = _mm512_xor_si512(sh[g], x1);
                        const __m512i sum = _mm512_add_epi64(a, b);
                        const __m512i rot = _mm512_rol_epi64(sum, 17);
                        const __m512i out = _mm512_add_epi64(rot, a);
                        const __mmask8 m = _mm512_cmp_epu64_mask(out, thrv, _MM_CMPINT_LT);
                        score[g] = _mm512_mask_add_epi64(score[g], m, score[g], wv);
                    }
                }
            } else {
                for (size_t i = 0; i < sn; ++i) {
                    const __m512i x0 = _mm512_set1_epi64(static_cast<long long>(x0p[i]));
                    const __m512i x1 = _mm512_set1_epi64(static_cast<long long>(x1p[i]));
                    for (int g = 0; g < UNROLL; ++g) {
                        const __m512i a = _mm512_xor_si512(sl[g], x0);
                        const __m512i b = _mm512_xor_si512(sh[g], x1);
                        const __m512i sum = _mm512_add_epi64(a, b);
                        const __m512i rot = _mm512_rol_epi64(sum, 17);
                        const __m512i out = _mm512_add_epi64(rot, a);
                        const __mmask8 m = _mm512_cmp_epu64_mask(out, thrv, _MM_CMPINT_NLT);
                        score[g] = _mm512_mask_add_epi64(score[g], m, score[g], wv);
                    }
                }
            }
        }
        for (int g = 0; g < UNROLL; ++g)
            _mm512_storeu_si512(scorep + base + g * 8, score[g]);
    }
}
#endif
#endif // BEDROCKSEED_FASTSCORE_X86

// Runtime dispatch for the generalized scorer. weighted=1 applies the mode-5 50/1 weights.
inline void scoreG(const SetG& s, const std::vector<uint64_t>& sl, const std::vector<uint64_t>& sh,
                   std::vector<int64_t>& scores, int weighted) {
    const size_t nc = sl.size();
    if (s.n == 0 || nc == 0) { scores.assign(nc, 0); return; }
#ifdef BEDROCKSEED_FASTSCORE_X86
    static const int isa = [] {
        if (__builtin_cpu_supports("avx512f")) return 2;
        if (__builtin_cpu_supports("avx2")) return 1;
        return 0;
    }();
    if (isa == 2) {
        const size_t np = (nc + 31) / 32 * 32;
        std::vector<uint64_t> a(np, 0), b(np, 0);
        std::copy(sl.begin(), sl.end(), a.begin());
        std::copy(sh.begin(), sh.end(), b.begin());
        scores.resize(np);
        score_g_avx512_u4(s, a.data(), b.data(), np, scores.data(), weighted);
        scores.resize(nc);
    } else if (isa == 1) {
        const size_t np = (nc + 15) / 16 * 16;
        std::vector<uint64_t> a(np, 0), b(np, 0);
        std::copy(sl.begin(), sl.end(), a.begin());
        std::copy(sh.begin(), sh.end(), b.begin());
        scores.resize(np);
        score_g_avx2_u4(s, a.data(), b.data(), np, scores.data(), weighted);
        scores.resize(nc);
    } else
#endif
    {
        scores.resize(nc);
        score_g_scalar(s, sl.data(), sh.data(), nc, scores.data(), weighted);
    }
}

} // namespace fastscore

#undef BEDROCKSEED_FASTSCORE_X86
