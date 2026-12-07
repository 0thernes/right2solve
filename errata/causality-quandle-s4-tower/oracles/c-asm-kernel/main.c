/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * ISO C11 + Hand-Written x86-64 NASM Assembly Differential & S_4 Clasp Verification Harness
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t dih_hh_formula_asm(uint64_t n);
extern uint64_t dih_commutes_asm(uint64_t n, uint64_t idx1, uint64_t idx2);
extern uint64_t dih_hh_bruteforce_asm(uint64_t n);
extern uint64_t s4_tower_term_asm(uint64_t m);

static uint64_t dih_hh_formula_c(uint64_t n) {
    if (n & 1ULL) {
        return n * n * n + 3ULL * n * n + 4ULL * n;
    }
    return n * n * n + 6ULL * n * n + 16ULL * n;
}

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
    return a.p[0] == b.p[0] && a.p[1] == b.p[1] && a.p[2] == b.p[2] && a.p[3] == b.p[3];
}

static Perm4 p4_qconj(Perm4 x, Perm4 y) { return p4_mul(p4_mul(p4_inv(y), x), y); }
static Perm4 p4_qconji(Perm4 x, Perm4 y) { return p4_mul(p4_mul(y, x), p4_inv(y)); }

static void gen_s4(Perm4 out[24]) {
    int idx = 0;
    for (uint8_t a = 0; a < 4; ++a)
        for (uint8_t b = 0; b < 4; ++b) if (b != a)
            for (uint8_t c = 0; c < 4; ++c) if (c != a && c != b) {
                uint8_t d = (uint8_t)(6 - a - b - c);
                out[idx++] = (Perm4){{a, b, c, d}};
            }
}

int main(void) {
    /* 1. Cross-check x86-64 ASM brute-force, ASM formula, and ISO C11 formula for D_1..D_30 */
    uint64_t d3_9[7] = {0};
    for (uint64_t n = 1; n <= 30; ++n) {
        uint64_t f_c = dih_hh_formula_c(n);
        uint64_t f_asm = dih_hh_formula_asm(n);
        uint64_t bf_asm = dih_hh_bruteforce_asm(n);
        if (f_c != f_asm || f_c != bf_asm) {
            fprintf(stderr, "FAIL: D_%llu mismatch c=%llu asm_f=%llu asm_bf=%llu\n",
                    (unsigned long long)n, (unsigned long long)f_c,
                    (unsigned long long)f_asm, (unsigned long long)bf_asm);
            return 1;
        }
        if (n >= 3 && n <= 9) d3_9[n - 3] = bf_asm;
    }

    /* 2. Cross-check S_4 clasp branching + ASM 16^m tower for m = 0..4 */
    Perm4 s4[24];
    gen_s4(s4);
    uint64_t bad_outputs = 0;
    uint64_t pair576_m1 = 0, pair576_m4 = 0;
    for (int i7 = 0; i7 < 24; ++i7) {
        for (int i6 = 0; i6 < 24; ++i6) {
            Perm4 x7 = s4[i7];
            Perm4 x8 = p4_qconj(x7, s4[i6]);
            Perm4 x9 = p4_qconj(x8, x7);
            Perm4 x10 = p4_qconji(x7, x9);
            Perm4 x11 = p4_qconj(x9, x10);
            Perm4 x12 = p4_qconji(x10, x11);
            Perm4 u = p4_qconj(x11, x12);
            Perm4 v = p4_qconji(x12, u);
            Perm4 t = p4_mul(p4_inv(v), u);
            Perm4 ps[24], qs[24];
            int mcnt = 0;
            for (int ia = 0; ia < 24; ++ia) {
                Perm4 al = s4[ia];
                Perm4 rhs = p4_mul(p4_mul(p4_mul(p4_mul(p4_inv(t), p4_inv(al)), t), al), t);
                if (p4_eq(al, rhs)) {
                    Perm4 k = p4_mul(al, p4_inv(v));
                    Perm4 p = p4_qconj(u, k);
                    Perm4 q = p4_qconj(v, k);
                    int seen = 0;
                    for (int s = 0; s < mcnt; ++s) {
                        if (p4_eq(ps[s], p) && p4_eq(qs[s], q)) { seen = 1; break; }
                    }
                    if (!seen) {
                        ps[mcnt] = p; qs[mcnt] = q; ++mcnt;
                        Perm4 x19 = p4_qconj(p, v);
                        Perm4 x20 = p4_qconj(q, v);
                        Perm4 x21 = p4_qconj(q, u);
                        Perm4 x22 = p4_qconj(p, u);
                        Perm4 out26 = p4_qconj(p4_qconji(x21, x20), x19);
                        Perm4 out25 = p4_qconj(p4_qconji(x22, x20), x19);
                        if (!p4_eq(out26, x7) || !p4_eq(out25, x8)) ++bad_outputs;
                    }
                }
            }
            if (mcnt == 1) ++pair576_m1;
            else if (mcnt == 4) ++pair576_m4;
        }
    }

    uint64_t tower_asm[5];
    uint64_t expected[5] = {1032ULL, 5352ULL, 74472ULL, 1180392ULL, 18875112ULL};
    for (uint64_t m = 0; m < 5; ++m) {
        tower_asm[m] = s4_tower_term_asm(m);
        if (tower_asm[m] != expected[m]) {
            fprintf(stderr, "FAIL: S4 ASM tower mismatch at m=%llu\n", (unsigned long long)m);
            return 2;
        }
    }
    if (pair576_m1 != 288ULL || pair576_m4 != 288ULL || bad_outputs != 0ULL) {
        fprintf(stderr, "FAIL: S4 576-pair branching mismatch\n");
        return 3;
    }

    printf("{\n"
           "  \"engine\": \"iso-c11-x86-64-nasm\",\n"
           "  \"dihedral_d1_to_d30_asm_matches_c\": true,\n"
           "  \"dihedral_d3_to_d9\": [%llu, %llu, %llu, %llu, %llu, %llu, %llu],\n"
           "  \"s4_576_pairs_mult1\": %llu,\n"
           "  \"s4_576_pairs_mult4\": %llu,\n"
           "  \"s4_wing_bad_outputs\": %llu,\n"
           "  \"s4_tower_l0_l4_asm\": [%llu, %llu, %llu, %llu, %llu]\n"
           "}\n",
           (unsigned long long)d3_9[0], (unsigned long long)d3_9[1], (unsigned long long)d3_9[2],
           (unsigned long long)d3_9[3], (unsigned long long)d3_9[4], (unsigned long long)d3_9[5],
           (unsigned long long)d3_9[6],
           (unsigned long long)pair576_m1, (unsigned long long)pair576_m4,
           (unsigned long long)bad_outputs,
           (unsigned long long)tower_asm[0], (unsigned long long)tower_asm[1],
           (unsigned long long)tower_asm[2], (unsigned long long)tower_asm[3],
           (unsigned long long)tower_asm[4]);
    return 0;
}
