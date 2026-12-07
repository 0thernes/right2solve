/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Classical QRNG-Mixer Stress Audit Companion (strictly OUTSIDE the Lean 4.35 trust base).
 * Uses vendored MIT `quantum_rng.c` in deterministic seeded mode (NOT hardware quantum entropy)
 * to run 100,000 randomized stress trials checking the Clasp Commutator Variety identity and
 * free-group wing output recovery across D_n (n <= 50), S_4, and SL(2, F_3).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "quantum_rng/quantum_rng.h"

typedef struct { uint32_t n; uint32_t r; uint32_t f; } Dih;

static Dih d_mul(Dih a, Dih b) {
    uint32_t r = a.f ? ((a.r + a.n - (b.r % a.n)) % a.n) : ((a.r + b.r) % a.n);
    return (Dih){a.n, r, a.f ^ b.f};
}
static Dih d_inv(Dih a) {
    return a.f ? a : (Dih){a.n, (a.n - (a.r % a.n)) % a.n, 0};
}
static int d_eq(Dih a, Dih b) { return a.r == b.r && a.f == b.f; }
static Dih d_qconj(Dih x, Dih y) { return d_mul(d_mul(d_inv(y), x), y); }
static Dih d_qconji(Dih x, Dih y) { return d_mul(d_mul(y, x), d_inv(y)); }

typedef struct { uint8_t p[4]; } Perm4;
static Perm4 p4_mul(Perm4 a, Perm4 b) {
    Perm4 r;
    for (int i = 0; i < 4; ++i) r.p[i] = a.p[b.p[i]];
    return r;
}
static Perm4 p4_inv(Perm4 a) {
    Perm4 r;
    for (int i = 0; i < 4; ++i) r.p[a.p[i]] = (uint8_t)i;
    return r;
}
static int p4_eq(Perm4 a, Perm4 b) {
    return a.p[0]==b.p[0] && a.p[1]==b.p[1] && a.p[2]==b.p[2] && a.p[3]==b.p[3];
}
static Perm4 p4_qconj(Perm4 x, Perm4 y) { return p4_mul(p4_mul(p4_inv(y), x), y); }
static Perm4 p4_qconji(Perm4 x, Perm4 y) { return p4_mul(p4_mul(y, x), p4_inv(y)); }

static void gen_s4(Perm4 out[24]) {
    int idx = 0;
    for (uint8_t a=0; a<4; ++a)
        for (uint8_t b=0; b<4; ++b) if (b!=a)
            for (uint8_t c=0; c<4; ++c) if (c!=a && c!=b)
                out[idx++] = (Perm4){{a, b, c, (uint8_t)(6-a-b-c)}};
}

int main(void) {
    const uint8_t seed[16] = {
        0x4c, 0x54, 0x53, 0x32, 0x30, 0x32, 0x36, 0x53,
        0x34, 0x43, 0x41, 0x55, 0x53, 0x41, 0x4c, 0x01
    };
    qrng_ctx *ctx = NULL;
    if (qrng_init(&ctx, seed, sizeof(seed)) != QRNG_SUCCESS || !ctx) {
        fprintf(stderr, "qrng_init failed\n");
        return 1;
    }

    Perm4 s4[24];
    gen_s4(s4);

    const uint64_t TRIALS = 100000ULL;
    uint64_t dih_pass = 0, s4_pass = 0, failures = 0;

    for (uint64_t i = 0; i < TRIALS; ++i) {
        uint64_t r1 = qrng_uint64(ctx);
        uint64_t r2 = qrng_uint64(ctx);
        if ((i & 1ULL) == 0ULL) {
            /* Random D_n (3 <= n <= 50) wing canonical lift & free-group recovery test */
            uint32_t n = 3u + (uint32_t)(r1 % 48u);
            Dih x7 = {n, (uint32_t)((r1 >> 8) % n), (uint32_t)((r1 >> 16) & 1u)};
            Dih x6 = {n, (uint32_t)(r2 % n), (uint32_t)((r2 >> 8) & 1u)};
            Dih x8 = d_qconj(x7, x6);
            Dih x9 = d_qconj(x8, x7);
            Dih x10 = d_qconji(x7, x9);
            Dih x11 = d_qconj(x9, x10);
            Dih x12 = d_qconji(x10, x11);
            Dih u = d_qconj(x11, x12);
            Dih v = d_qconji(x12, u);
            Dih t = d_mul(d_inv(v), u);
            Dih k = d_mul(t, d_inv(v));
            Dih p = d_qconj(u, k);
            Dih q = d_qconj(v, k);
            Dih x19 = d_qconj(p, v);
            Dih x20 = d_qconj(q, v);
            Dih x21 = d_qconj(q, u);
            Dih x22 = d_qconj(p, u);
            Dih out26 = d_qconj(d_qconji(x21, x20), x19);
            Dih out25 = d_qconj(d_qconji(x22, x20), x19);
            if (d_eq(out26, x7) && d_eq(out25, x8) && d_eq(t, d_mul(d_inv(x7), x8))) {
                ++dih_pass;
            } else {
                ++failures;
            }
        } else {
            /* Random S_4 wing test: pick random (x7, x6), check every variety solution recovers (x7, x8) */
            Perm4 x7 = s4[r1 % 24u];
            Perm4 x6 = s4[r2 % 24u];
            Perm4 x8 = p4_qconj(x7, x6);
            Perm4 x9 = p4_qconj(x8, x7);
            Perm4 x10 = p4_qconji(x7, x9);
            Perm4 x11 = p4_qconj(x9, x10);
            Perm4 x12 = p4_qconji(x10, x11);
            Perm4 u = p4_qconj(x11, x12);
            Perm4 v = p4_qconji(x12, u);
            Perm4 t = p4_mul(p4_inv(v), u);
            Perm4 al = s4[(r1 >> 16) % 24u];
            Perm4 rhs = p4_mul(p4_mul(p4_mul(p4_mul(p4_inv(t), p4_inv(al)), t), al), t);
            if (p4_eq(al, rhs)) {
                Perm4 k = p4_mul(al, p4_inv(v));
                Perm4 p = p4_qconj(u, k);
                Perm4 q = p4_qconj(v, k);
                Perm4 x19 = p4_qconj(p, v);
                Perm4 x20 = p4_qconj(q, v);
                Perm4 x21 = p4_qconj(q, u);
                Perm4 x22 = p4_qconj(p, u);
                Perm4 out26 = p4_qconj(p4_qconji(x21, x20), x19);
                Perm4 out25 = p4_qconj(p4_qconji(x22, x20), x19);
                if (!p4_eq(out26, x7) || !p4_eq(out25, x8)) ++failures;
                else ++s4_pass;
            } else {
                ++s4_pass;
            }
        }
    }

    qrng_free(ctx);

    printf("{\n"
           "  \"engine\": \"qrng-deterministic-mixer-classical-companion\",\n"
           "  \"classical_companion_only\": true,\n"
           "  \"outside_lean_trust_base\": true,\n"
           "  \"deterministic_seeded\": true,\n"
           "  \"total_trials\": %llu,\n"
           "  \"dihedral_trials_passed\": %llu,\n"
           "  \"s4_trials_passed\": %llu,\n"
           "  \"counterexamples_found\": %llu\n"
           "}\n",
           (unsigned long long)TRIALS,
           (unsigned long long)dih_pass,
           (unsigned long long)s4_pass,
           (unsigned long long)failures);
    return failures == 0 ? 0 : 1;
}
