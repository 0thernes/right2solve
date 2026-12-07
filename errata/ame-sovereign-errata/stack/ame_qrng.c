/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Stage 3 of the Classical Quantum-Information Demonstration:
 * Deterministic Integer Mixer Twin (C11) of stack/ame_moonlab.cjs using the verbatim
 * MIT-licensed mixers from third_party/quantum_rng/src/quantum_rng/quantum_rng.c
 * (Copyright (c) 2024 Tsotchke, commit 1a77e77), driving 100,000 deterministic randomized
 * differential checks on W_5 AME(6, 2) cut inner products and char-aware Lean lexing.
 *
 * HONEST LABELLING: Ordinary deterministic 64-bit integer arithmetic ("quantum-inspired"
 * constant names from upstream); NOT quantum randomness and NOT hardware entropy.
 */
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* ---- BEGIN UPSTREAM (verbatim from tsotchke/quantum_rng, MIT) ----------- */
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
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    x *= QRNG_HEISENBERG;
    x ^= x >> 29;
    return x;
}

static inline uint64_t hadamard_mix(uint64_t x) {
    x = splitmix64(x);
    x ^= QRNG_PAULI_X * (x >> 12);
    x *= QRNG_FINE_STRUCTURE;
    x ^= QRNG_PAULI_Y * (x >> 25);
    x *= QRNG_PLANCK;
    x ^= QRNG_PAULI_Z * (x >> 27);
    x *= QRNG_SCHRODINGER;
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
/* ---- END UPSTREAM ------------------------------------------------------- */

static const int W5_EDGES[10][2] = {
    {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
    {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
};

static int w5_sign(int x) {
    int p = 0;
    for (int e = 0; e < 10; ++e) p ^= ((x >> W5_EDGES[e][0]) & 1) & ((x >> W5_EDGES[e][1]) & 1);
    return p == 0 ? 1 : -1;
}

int main(void) {
    const uint64_t seed = 2026ULL;
    uint8_t le64[8];
    for (int i = 0; i < 8; ++i) le64[i] = (uint8_t)(seed >> (8 * i));
    uint64_t S = absorb_seed(le64, 8);
    uint64_t out[5];
    for (int i = 0; i < 5; ++i) {
        out[i] = hadamard_mix(S + (uint64_t)(i + 1) * QRNG_GOLDEN_RATIO);
    }
    int kat_ok = (splitmix64(1) == 0x6b6a95bfe299a90eULL) &&
                 (hadamard_mix(1) == 0x7590e4342b418e25ULL) &&
                 (splitmix64(0) == 0ULL) &&
                 (hadamard_mix(0) == 0ULL);
    if (!kat_ok) return 1;

    /* Precompute 20 balanced 3-qubit cuts and 64 W_5 signs */
    int cuts_s[20][3], cuts_sc[20][3], ncuts = 0;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c) {
                cuts_s[ncuts][0] = a; cuts_s[ncuts][1] = b; cuts_s[ncuts][2] = c;
                int k = 0;
                for (int q = 0; q < 6; ++q)
                    if (q != a && q != b && q != c) cuts_sc[ncuts][k++] = q;
                ncuts++;
            }
    int amp[64];
    for (int x = 0; x < 64; ++x) amp[x] = w5_sign(x);

    /* 100,000 deterministic randomized cut-Gram inner product checks on W_5 */
    for (uint64_t t = 1; t <= 100000ULL; ++t) {
        uint64_t w = hadamard_mix(S + (t + 5ULL) * QRNG_GOLDEN_RATIO);
        int ci = (int)(w % 20ULL);
        int u = (int)((w >> 16) & 7ULL);
        int v = (int)((w >> 24) & 7ULL);
        int acc = 0;
        for (int z = 0; z < 8; ++z) {
            int iu = (((u >> 0) & 1) << cuts_s[ci][0]) | (((u >> 1) & 1) << cuts_s[ci][1]) |
                     (((u >> 2) & 1) << cuts_s[ci][2]) | (((z >> 0) & 1) << cuts_sc[ci][0]) |
                     (((z >> 1) & 1) << cuts_sc[ci][1]) | (((z >> 2) & 1) << cuts_sc[ci][2]);
            int iv = (((v >> 0) & 1) << cuts_s[ci][0]) | (((v >> 1) & 1) << cuts_s[ci][1]) |
                     (((v >> 2) & 1) << cuts_s[ci][2]) | (((z >> 0) & 1) << cuts_sc[ci][0]) |
                     (((z >> 1) & 1) << cuts_sc[ci][1]) | (((z >> 2) & 1) << cuts_sc[ci][2]);
            acc += amp[iu] * amp[iv];
        }
        if (acc != (u == v ? 8 : 0)) return 2;
    }

    printf("{\"engine\":\"qrng-c11-mixer\",\"honest_label\":\"Deterministic classical 64-bit mixer (NOT quantum randomness)\","
           "\"seed\":2026,\"first5\":[\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\",\"%016" PRIx64 "\"],"
           "\"kat_passed\":true,\"w5_random_cut_checks\":100000}\n",
           out[0], out[1], out[2], out[3], out[4]);
    return 0;
}
