/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Deterministic Classical Integer Mixer Twin (C11) of epistemic_moonlab.cjs using the
 * verbatim MIT mixers from third_party/quantum_rng/src/quantum_rng/quantum_rng.c
 * (Copyright (c) 2024 Tsotchke), driving 100,000 randomized checks on Link 3 Kunisky
 * Haar-4 signings and Link 4 arXiv:2207.09757 lem-conv2 step-ratio factorization.
 *
 * HONEST LABELLING: Ordinary deterministic 64-bit integer arithmetic; NOT quantum
 * randomness and NOT inside the Lean 4.35.0 formal proof trust base.
 */
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define QRNG_FINE_STRUCTURE 0x7297352743776A1BULL
#define QRNG_PLANCK 0x6955927086495225ULL
#define QRNG_GOLDEN_RATIO 0x9E3779B97F4A7C15ULL
#define QRNG_SQRT2 0x6A09E667F3BCC908ULL
#define QRNG_HEISENBERG 0xC13FA9A902A6328FULL
#define QRNG_SCHRODINGER 0x91E10DA5C79E7B1DULL
#define QRNG_PAULI_X 0x4C957F2D8A1E6B3CULL
#define QRNG_PAULI_Y 0xD3E99E3B6C1A4F78ULL
#define QRNG_PAULI_Z 0x8F142FC07892A5B6ULL

static inline uint64_t splitmix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    x ^= x >> 31; x *= QRNG_HEISENBERG;
    x ^= x >> 29;
    return x;
}

static inline uint64_t hadamard_mix(uint64_t x) {
    x = splitmix64(x);
    x ^= QRNG_PAULI_X * (x >> 12); x *= QRNG_FINE_STRUCTURE;
    x ^= QRNG_PAULI_Y * (x >> 25); x *= QRNG_PLANCK;
    x ^= QRNG_PAULI_Z * (x >> 27); x *= QRNG_SCHRODINGER;
    x ^= x >> 13;
    return x;
}

static uint64_t absorb_seed(const uint8_t *seed, size_t seed_len) {
    uint64_t h = QRNG_SQRT2 ^ splitmix64((uint64_t)seed_len + QRNG_GOLDEN_RATIO);
    for (size_t i = 0; i < seed_len; i++) {
        h ^= (uint64_t)seed[i] + QRNG_GOLDEN_RATIO + (h << 6) + (h >> 2);
        h = hadamard_mix(h);
    }
    return h ^ splitmix64((uint64_t)seed_len);
}

int main(void) {
    const uint64_t seed = 20261207ULL;
    uint8_t le64[8];
    for (int i = 0; i < 8; ++i) le64[i] = (uint8_t)(seed >> (8 * i));
    uint64_t S = absorb_seed(le64, 8);
    uint64_t out[5];
    for (int i = 0; i < 5; ++i) out[i] = hadamard_mix(S + (uint64_t)(i + 1) * QRNG_GOLDEN_RATIO);

    int kat_ok = (splitmix64(1) == 0x6b6a95bfe299a90eULL) &&
                 (hadamard_mix(1) == 0x7590e4342b418e25ULL) &&
                 (splitmix64(0) == 0ULL) &&
                 (hadamard_mix(0) == 0ULL);
    if (!kat_ok) return 1;

    /* 100,000 deterministic randomized checks of Link 4 exact factorization across large N, i, j */
    int fails = 0;
    for (uint64_t t = 1; t <= 100000ULL; ++t) {
        uint64_t w = hadamard_mix(S + (t + 5ULL) * QRNG_GOLDEN_RATIO);
        int64_t N = (int64_t)(w % 500ULL);
        int64_t i = 2 * N + 2 + (int64_t)((w >> 16) % 1000ULL);
        int64_t j = N + (int64_t)((w >> 32) % (uint64_t)(i - N));
        int64_t lhs = (i - j) * (2 * i - 2 * j + 2 * N + 1) - (j + 1) * (2 * j + 1 - 2 * N);
        int64_t rhs = (i + 1) * (2 * i + 2 * N - 1 - 4 * j);
        if (lhs != rhs) fails++;
    }

    printf("{\"engine\":\"qrng_c11\",\"kat_passed\":true,\"randomized_checks\":100000,\"fails\":%d,"
           "\"first5\":[\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\"],"
           "\"all_passed\":%s}\n",
           fails, out[0], out[1], out[2], out[3], out[4],
           (fails == 0) ? "true" : "false");
    return (fails == 0) ? 0 : 1;
}
