#pragma once

// Exact class-segmented scoring for the beam search in blocks.cpp.
//
// solve() extends a 40-bit seed prefix one bit at a time and scores every
// extension against the observations in xvs.  For an observation (xv, p, ret)
// the original get<ITER>() template computes a 64-bit output word `out` and
// tests
//
//     float r = (out >> 40) * 0x1.0p-24;
//     return double(r) < p;
//
// `out >> 40` is a 24-bit integer and multiplying it by 2^-24 is exact in
// double, so the test is exactly the integer comparison
//
//     (out >> 40) < threshold,   threshold = ceil(p * 2^24).
//
// Observations are grouped by (threshold, expected outcome).  Every member of
// a group has the same comparison and the same mismatch weight, so the inner
// loops are branch-free and contain no floating point.  The score of a
// candidate is the sum over all observations of
//
//     weight   if ((out >> 40) < threshold) != expected,
//     0        otherwise.
//
// Modes 1-3 score the direct output word
//
//     a = seed_low ^ xv
//     out = rotate_left(a + seed_high, 17) + a.
//
// Modes 4 and 5 first advance (xv, 0) through the same xoshiro step as
// get<ITER>() (ITER = 1 for mode 4, 2 for mode 5), giving (x0, x1), and then
// score the generalized output word
//
//     a = seed_low ^ x0,  b = seed_high ^ x1
//     out = rotate_left(a + b, 17) + a.
//
// Mode 5 adds 50 instead of 1 for a mismatching observation with
// expected == true (the rare class), as the original loop does.
//
// Both scorers have AVX-512 (eight candidates per vector) and AVX2 (four
// candidates per vector) implementations.  detect_instruction_set() reports
// which one the CPU supports at run time with __builtin_cpu_supports(), or
// InstructionSet::unavailable on non-x86 targets, compilers without GNU
// function target attributes, and CPUs without AVX2.  Only call a scorer when
// the result is not unavailable: solve() keeps the original upstream scalar
// loop as the fallback, so that path is unchanged code by construction.

#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <map>
#include <tuple>
#include <utility>
#include <vector>

#if (defined(__GNUC__) || defined(__clang__)) && \
    (defined(__x86_64__) || defined(_M_X64))
#include <immintrin.h>
#define BEAM_SCORE_HAS_X86_SIMD 1
#else
#define BEAM_SCORE_HAS_X86_SIMD 0
#endif

namespace beam_score {

using Observation = std::tuple<uint64_t, double, bool>;

// The observations falling into one (threshold, expected outcome) class share
// the same comparison and weight.  [begin, end) indexes the scorer's item
// array.
struct ScoreClass {
    uint32_t threshold;  // ceil(p * 2^24), clamped to [0, 2^24]
    bool expected;       // original observation's ret value
    int64_t weight;      // added when the expectation is violated
    size_t begin;
    size_t end;
};

// Modes 1-3: each observation contributes one xv value.
struct DirectScorer {
    std::vector<uint64_t> values;  // xv, grouped by class
    std::vector<ScoreClass> classes;
    bool empty() const { return classes.empty(); }
};

// Modes 4-5: each observation contributes the pair (x0, x1) that is xored
// into the low and high halves of the seed prefix.
struct GeneralizedScorer {
    std::vector<uint64_t> low_terms;   // x0
    std::vector<uint64_t> high_terms;  // x1
    std::vector<ScoreClass> classes;
    bool empty() const { return classes.empty(); }
};

// Exact integer form of `double((out >> 40) * 0x1.0p-24) < p`: the scaling by
// 2^-24 is exact in double, `out >> 40` is an integer in [0, 2^24), and
// p >= 1 (respectively p <= 0) makes the comparison always true (false).
inline uint32_t threshold_from_probability(double probability) {
    const double scaled = probability * 16777216.0;
    if (scaled <= 0.0)
        return 0;
    if (scaled >= 16777216.0)
        return 16777216;
    return static_cast<uint32_t>(std::ceil(scaled));
}

// One xoshiro step, identical to the body of the loop in get<ITER>().
inline void xoshiro_step(uint64_t& low, uint64_t& high) {
    const uint64_t mixed = low ^ high;
    low = std::rotl(low, 49) ^ mixed ^ (mixed << 21);
    high = std::rotl(mixed, 28);
}

inline DirectScorer make_direct_scorer(const std::vector<Observation>& observations) {
    DirectScorer scorer;
    std::map<std::pair<uint32_t, bool>, std::vector<uint64_t>> groups;
    for (const Observation& observation : observations) {
        const uint32_t threshold = threshold_from_probability(std::get<1>(observation));
        const bool expected = std::get<2>(observation);
        groups[{threshold, expected}].push_back(std::get<0>(observation));
    }
    scorer.values.reserve(observations.size());
    scorer.classes.reserve(groups.size());
    for (auto& [key, values] : groups) {
        const size_t begin = scorer.values.size();
        scorer.values.insert(scorer.values.end(), values.begin(), values.end());
        scorer.classes.push_back({key.first, key.second, 1, begin, scorer.values.size()});
    }
    return scorer;
}

// `weight_rare_outcome` is true for mode 5: a mismatch on an observation with
// expected == true counts 50 instead of 1.
inline GeneralizedScorer make_generalized_scorer(const std::vector<Observation>& observations,
                                                 int xoshiro_steps, bool weight_rare_outcome) {
    GeneralizedScorer scorer;
    std::map<std::pair<uint32_t, bool>, std::vector<std::pair<uint64_t, uint64_t>>> groups;
    for (const Observation& observation : observations) {
        const uint32_t threshold = threshold_from_probability(std::get<1>(observation));
        const bool expected = std::get<2>(observation);
        uint64_t low_term = std::get<0>(observation);
        uint64_t high_term = 0;
        for (int step = 0; step < xoshiro_steps; ++step)
            xoshiro_step(low_term, high_term);
        groups[{threshold, expected}].push_back({low_term, high_term});
    }
    scorer.low_terms.reserve(observations.size());
    scorer.high_terms.reserve(observations.size());
    scorer.classes.reserve(groups.size());
    for (auto& [key, terms] : groups) {
        const size_t begin = scorer.low_terms.size();
        for (const auto& term : terms) {
            scorer.low_terms.push_back(term.first);
            scorer.high_terms.push_back(term.second);
        }
        const int64_t weight = weight_rare_outcome && key.second ? 50 : 1;
        scorer.classes.push_back({key.first, key.second, weight, begin, scorer.low_terms.size()});
    }
    return scorer;
}

#if BEAM_SCORE_HAS_X86_SIMD

// ---------------------------------------------------------------- AVX2
//
// Four candidates per 256-bit vector, four vectors (16 candidates) per loop
// step.  The target attribute compiles only this function for AVX2, so no
// global -mavx2 flag is needed.

__attribute__((target("avx2")))
inline void score_direct_avx2(const DirectScorer& scorer, const uint64_t* seed_low,
                              const uint64_t* seed_high, size_t candidate_count, int64_t* scores) {
    constexpr int unroll = 4;
    constexpr size_t candidates_per_vector = 4;
    constexpr size_t step = unroll * candidates_per_vector;
    assert(candidate_count % step == 0);
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < candidate_count; base += step) {
        __m256i low[unroll], high[unroll], totals[unroll];
        for (int group = 0; group < unroll; ++group) {
            low[group] = _mm256_loadu_si256(
                reinterpret_cast<const __m256i*>(seed_low + base + group * candidates_per_vector));
            high[group] = _mm256_loadu_si256(
                reinterpret_cast<const __m256i*>(seed_high + base + group * candidates_per_vector));
            totals[group] = _mm256_setzero_si256();
        }
        for (const ScoreClass& score_class : scorer.classes) {
            const uint64_t* __restrict values = scorer.values.data() + score_class.begin;
            const size_t count = score_class.end - score_class.begin;
            const __m256i threshold = _mm256_set1_epi64x(
                static_cast<long long>(score_class.threshold) - (score_class.expected ? 1 : 0));
            const __m256i weight = _mm256_set1_epi64x(score_class.weight);
            for (size_t i = 0; i < count; ++i) {
                const __m256i value = _mm256_set1_epi64x(static_cast<long long>(values[i]));
                for (int group = 0; group < unroll; ++group) {
                    const __m256i a = _mm256_xor_si256(low[group], value);
                    const __m256i sum = _mm256_add_epi64(a, high[group]);
                    const __m256i rotated =
                        _mm256_or_si256(_mm256_slli_epi64(sum, 17), _mm256_srli_epi64(sum, 47));
                    const __m256i output = _mm256_add_epi64(rotated, a);
                    const __m256i top = _mm256_srli_epi64(output, 40);
                    const __m256i mask = score_class.expected
                                             ? _mm256_cmpgt_epi64(top, threshold)   // top >= threshold
                                             : _mm256_cmpgt_epi64(threshold, top);  // top < threshold
                    totals[group] =
                        _mm256_add_epi64(totals[group], _mm256_and_si256(mask, weight));
                }
            }
        }
        for (int group = 0; group < unroll; ++group)
            _mm256_storeu_si256(reinterpret_cast<__m256i*>(scores + base + group * candidates_per_vector),
                                totals[group]);
    }
}

__attribute__((target("avx2")))
inline void score_generalized_avx2(const GeneralizedScorer& scorer, const uint64_t* seed_low,
                                   const uint64_t* seed_high, size_t candidate_count,
                                   int64_t* scores) {
    constexpr int unroll = 4;
    constexpr size_t candidates_per_vector = 4;
    constexpr size_t step = unroll * candidates_per_vector;
    assert(candidate_count % step == 0);
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < candidate_count; base += step) {
        __m256i low[unroll], high[unroll], totals[unroll];
        for (int group = 0; group < unroll; ++group) {
            low[group] = _mm256_loadu_si256(
                reinterpret_cast<const __m256i*>(seed_low + base + group * candidates_per_vector));
            high[group] = _mm256_loadu_si256(
                reinterpret_cast<const __m256i*>(seed_high + base + group * candidates_per_vector));
            totals[group] = _mm256_setzero_si256();
        }
        for (const ScoreClass& score_class : scorer.classes) {
            const uint64_t* __restrict low_terms = scorer.low_terms.data() + score_class.begin;
            const uint64_t* __restrict high_terms = scorer.high_terms.data() + score_class.begin;
            const size_t count = score_class.end - score_class.begin;
            const __m256i threshold = _mm256_set1_epi64x(
                static_cast<long long>(score_class.threshold) - (score_class.expected ? 1 : 0));
            const __m256i weight = _mm256_set1_epi64x(score_class.weight);
            for (size_t i = 0; i < count; ++i) {
                const __m256i low_term = _mm256_set1_epi64x(static_cast<long long>(low_terms[i]));
                const __m256i high_term = _mm256_set1_epi64x(static_cast<long long>(high_terms[i]));
                for (int group = 0; group < unroll; ++group) {
                    const __m256i a = _mm256_xor_si256(low[group], low_term);
                    const __m256i b = _mm256_xor_si256(high[group], high_term);
                    const __m256i sum = _mm256_add_epi64(a, b);
                    const __m256i rotated =
                        _mm256_or_si256(_mm256_slli_epi64(sum, 17), _mm256_srli_epi64(sum, 47));
                    const __m256i output = _mm256_add_epi64(rotated, a);
                    const __m256i top = _mm256_srli_epi64(output, 40);
                    const __m256i mask = score_class.expected
                                             ? _mm256_cmpgt_epi64(top, threshold)
                                             : _mm256_cmpgt_epi64(threshold, top);
                    totals[group] =
                        _mm256_add_epi64(totals[group], _mm256_and_si256(mask, weight));
                }
            }
        }
        for (int group = 0; group < unroll; ++group)
            _mm256_storeu_si256(reinterpret_cast<__m256i*>(scores + base + group * candidates_per_vector),
                                totals[group]);
    }
}

// ---------------------------------------------------------------- AVX-512
//
// Eight candidates per 512-bit vector, four vectors (32 candidates) per loop
// step.  The compare is unsigned on the 24-bit top of the output word, so the
// whole score range (including a threshold of 2^24) is handled exactly.

__attribute__((target("avx512f")))
inline void score_direct_avx512(const DirectScorer& scorer, const uint64_t* seed_low,
                                const uint64_t* seed_high, size_t candidate_count, int64_t* scores) {
    constexpr int unroll = 4;
    constexpr size_t candidates_per_vector = 8;
    constexpr size_t step = unroll * candidates_per_vector;
    assert(candidate_count % step == 0);
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < candidate_count; base += step) {
        __m512i low[unroll], high[unroll], totals[unroll];
        for (int group = 0; group < unroll; ++group) {
            low[group] = _mm512_loadu_si512(seed_low + base + group * candidates_per_vector);
            high[group] = _mm512_loadu_si512(seed_high + base + group * candidates_per_vector);
            totals[group] = _mm512_setzero_si512();
        }
        for (const ScoreClass& score_class : scorer.classes) {
            const uint64_t* __restrict values = scorer.values.data() + score_class.begin;
            const size_t count = score_class.end - score_class.begin;
            const __m512i threshold = _mm512_set1_epi64(score_class.threshold);
            const __m512i weight = _mm512_set1_epi64(score_class.weight);
            for (size_t i = 0; i < count; ++i) {
                const __m512i value = _mm512_set1_epi64(static_cast<long long>(values[i]));
                for (int group = 0; group < unroll; ++group) {
                    const __m512i a = _mm512_xor_si512(low[group], value);
                    const __m512i sum = _mm512_add_epi64(a, high[group]);
                    const __m512i rotated = _mm512_rol_epi64(sum, 17);
                    const __m512i output = _mm512_add_epi64(rotated, a);
                    const __m512i top = _mm512_srli_epi64(output, 40);
                    const __mmask8 mismatch = score_class.expected
                        ? _mm512_cmp_epu64_mask(top, threshold, _MM_CMPINT_NLT)
                        : _mm512_cmp_epu64_mask(top, threshold, _MM_CMPINT_LT);
                    totals[group] = _mm512_mask_add_epi64(totals[group], mismatch, totals[group], weight);
                }
            }
        }
        for (int group = 0; group < unroll; ++group)
            _mm512_storeu_si512(scores + base + group * candidates_per_vector, totals[group]);
    }
}

__attribute__((target("avx512f")))
inline void score_generalized_avx512(const GeneralizedScorer& scorer, const uint64_t* seed_low,
                                     const uint64_t* seed_high, size_t candidate_count,
                                     int64_t* scores) {
    constexpr int unroll = 4;
    constexpr size_t candidates_per_vector = 8;
    constexpr size_t step = unroll * candidates_per_vector;
    assert(candidate_count % step == 0);
#pragma omp parallel for schedule(static)
    for (size_t base = 0; base < candidate_count; base += step) {
        __m512i low[unroll], high[unroll], totals[unroll];
        for (int group = 0; group < unroll; ++group) {
            low[group] = _mm512_loadu_si512(seed_low + base + group * candidates_per_vector);
            high[group] = _mm512_loadu_si512(seed_high + base + group * candidates_per_vector);
            totals[group] = _mm512_setzero_si512();
        }
        for (const ScoreClass& score_class : scorer.classes) {
            const uint64_t* __restrict low_terms = scorer.low_terms.data() + score_class.begin;
            const uint64_t* __restrict high_terms = scorer.high_terms.data() + score_class.begin;
            const size_t count = score_class.end - score_class.begin;
            const __m512i threshold = _mm512_set1_epi64(score_class.threshold);
            const __m512i weight = _mm512_set1_epi64(score_class.weight);
            for (size_t i = 0; i < count; ++i) {
                const __m512i low_term = _mm512_set1_epi64(static_cast<long long>(low_terms[i]));
                const __m512i high_term = _mm512_set1_epi64(static_cast<long long>(high_terms[i]));
                for (int group = 0; group < unroll; ++group) {
                    const __m512i a = _mm512_xor_si512(low[group], low_term);
                    const __m512i b = _mm512_xor_si512(high[group], high_term);
                    const __m512i sum = _mm512_add_epi64(a, b);
                    const __m512i rotated = _mm512_rol_epi64(sum, 17);
                    const __m512i output = _mm512_add_epi64(rotated, a);
                    const __m512i top = _mm512_srli_epi64(output, 40);
                    const __mmask8 mismatch = score_class.expected
                        ? _mm512_cmp_epu64_mask(top, threshold, _MM_CMPINT_NLT)
                        : _mm512_cmp_epu64_mask(top, threshold, _MM_CMPINT_LT);
                    totals[group] = _mm512_mask_add_epi64(totals[group], mismatch, totals[group], weight);
                }
            }
        }
        for (int group = 0; group < unroll; ++group)
            _mm512_storeu_si512(scores + base + group * candidates_per_vector, totals[group]);
    }
}

#endif  // BEAM_SCORE_HAS_X86_SIMD

// ---------------------------------------------------------------- runtime dispatch

enum class InstructionSet { unavailable, avx2, avx512 };

// The result is cached after the first call.  __builtin_cpu_supports() also
// accounts for the operating system's vector state support.  unavailable means
// that no vector scorer may be used: solve() then runs its original scalar
// loop.
inline InstructionSet detect_instruction_set() {
#if BEAM_SCORE_HAS_X86_SIMD
    static const InstructionSet instruction_set = [] {
        if (__builtin_cpu_supports("avx512f"))
            return InstructionSet::avx512;
        if (__builtin_cpu_supports("avx2"))
            return InstructionSet::avx2;
        return InstructionSet::unavailable;
    }();
    return instruction_set;
#else
    return InstructionSet::unavailable;
#endif
}

// Computes one score per candidate and resizes `scores` to seed_low.size().
// The caller must have checked detect_instruction_set() != unavailable.
// AVX-512 is used when the CPU supports it, otherwise AVX2; candidate arrays
// are padded to the vector width internally, so every candidate count works.
inline void score_direct(const DirectScorer& scorer, const std::vector<uint64_t>& seed_low,
                         const std::vector<uint64_t>& seed_high, std::vector<int64_t>& scores) {
    assert(seed_low.size() == seed_high.size());
    const size_t candidate_count = seed_low.size();
    if (scorer.empty() || candidate_count == 0) {
        scores.assign(candidate_count, 0);
        return;
    }
#if BEAM_SCORE_HAS_X86_SIMD
    const InstructionSet instruction_set = detect_instruction_set();
    if (instruction_set == InstructionSet::avx512) {
        const size_t padded_count = (candidate_count + 31) / 32 * 32;
        std::vector<uint64_t> padded_low(padded_count, 0), padded_high(padded_count, 0);
        std::copy(seed_low.begin(), seed_low.end(), padded_low.begin());
        std::copy(seed_high.begin(), seed_high.end(), padded_high.begin());
        scores.resize(padded_count);
        score_direct_avx512(scorer, padded_low.data(), padded_high.data(), padded_count, scores.data());
        scores.resize(candidate_count);
        return;
    }
    if (instruction_set == InstructionSet::avx2) {
        const size_t padded_count = (candidate_count + 15) / 16 * 16;
        std::vector<uint64_t> padded_low(padded_count, 0), padded_high(padded_count, 0);
        std::copy(seed_low.begin(), seed_low.end(), padded_low.begin());
        std::copy(seed_high.begin(), seed_high.end(), padded_high.begin());
        scores.resize(padded_count);
        score_direct_avx2(scorer, padded_low.data(), padded_high.data(), padded_count, scores.data());
        scores.resize(candidate_count);
        return;
    }
#endif
    // solve() only calls this when detect_instruction_set() is avx2 or avx512;
    // it runs the original scalar loop otherwise.
    assert(false);
    scores.assign(candidate_count, 0);
}

inline void score_generalized(const GeneralizedScorer& scorer, const std::vector<uint64_t>& seed_low,
                              const std::vector<uint64_t>& seed_high, std::vector<int64_t>& scores) {
    assert(seed_low.size() == seed_high.size());
    const size_t candidate_count = seed_low.size();
    if (scorer.empty() || candidate_count == 0) {
        scores.assign(candidate_count, 0);
        return;
    }
#if BEAM_SCORE_HAS_X86_SIMD
    const InstructionSet instruction_set = detect_instruction_set();
    if (instruction_set == InstructionSet::avx512) {
        const size_t padded_count = (candidate_count + 31) / 32 * 32;
        std::vector<uint64_t> padded_low(padded_count, 0), padded_high(padded_count, 0);
        std::copy(seed_low.begin(), seed_low.end(), padded_low.begin());
        std::copy(seed_high.begin(), seed_high.end(), padded_high.begin());
        scores.resize(padded_count);
        score_generalized_avx512(scorer, padded_low.data(), padded_high.data(), padded_count,
                                 scores.data());
        scores.resize(candidate_count);
        return;
    }
    if (instruction_set == InstructionSet::avx2) {
        const size_t padded_count = (candidate_count + 15) / 16 * 16;
        std::vector<uint64_t> padded_low(padded_count, 0), padded_high(padded_count, 0);
        std::copy(seed_low.begin(), seed_low.end(), padded_low.begin());
        std::copy(seed_high.begin(), seed_high.end(), padded_high.begin());
        scores.resize(padded_count);
        score_generalized_avx2(scorer, padded_low.data(), padded_high.data(), padded_count,
                               scores.data());
        scores.resize(candidate_count);
        return;
    }
#endif
    // solve() only calls this when detect_instruction_set() is avx2 or avx512;
    // it runs the original scalar loop otherwise.
    assert(false);
    scores.assign(candidate_count, 0);
}

// Front end matching the mode numbering of solve().  Modes 1-3 use the direct
// scorer; mode 4 advances every observation once and mode 5 twice, and mode 5
// uses the 50/1 rare-class weights of the original loop.  Construct and use it
// only when detect_instruction_set() != InstructionSet::unavailable.
struct BeamScorer {
    DirectScorer direct;
    GeneralizedScorer generalized;
    bool generalized_used = false;

    BeamScorer() = default;

    BeamScorer(const std::vector<Observation>& observations, int mode) {
        assert(1 <= mode && mode <= 5);
        if (mode <= 3) {
            direct = make_direct_scorer(observations);
        } else {
            generalized = make_generalized_scorer(observations, mode == 4 ? 1 : 2, mode == 5);
            generalized_used = true;
        }
    }

    void score(const std::vector<uint64_t>& seed_low, const std::vector<uint64_t>& seed_high,
               std::vector<int64_t>& scores) const {
        if (generalized_used)
            score_generalized(generalized, seed_low, seed_high, scores);
        else
            score_direct(direct, seed_low, seed_high, scores);
    }
};

}  // namespace beam_score
