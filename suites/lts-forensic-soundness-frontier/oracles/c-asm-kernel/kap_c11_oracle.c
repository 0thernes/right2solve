/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * ISO C11 + Hand-Written x86-64 NASM Assembly Independent Differential Oracle.
 * Strictly outside the Lean 4 trust base.
 * Supports `-DMUTANT_ID=1..6` for automated 6/6 mutation-kill testing.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef MUTANT_ID
#define MUTANT_ID 0
#endif

extern void kap_eval_C_asm(const uint32_t h[10], uint32_t out_C[10]);

static void kap_eval_C_ref(const uint32_t h[10], uint32_t out_C[10]) {
    uint32_t L[11] = {0}, U[11] = {0};
    for (int k = 1; k <= 10; ++k) {
        L[k] = L[k - 1] + h[k - 1];
        U[k] = U[k - 1] + h[10 - k];
    }
    uint32_t m = L[10] / 2;
    out_C[0] = m;
    for (int d = 1; d <= 9; ++d) {
        uint32_t best = 0;
        for (int y = 0; y <= 9 - d; ++y) {
            uint32_t a = U[10 - d - y];
            uint32_t b = L[y + 1];
            uint32_t v = a < b ? a : b;
            if (m < v) v = m;
            if (v > best) best = v;
        }
        out_C[d] = best;
    }
}

static void adj_rs(int r, int s, int32_t a[10]) {
    memset(a, 0, 10 * sizeof(int32_t));
    a[10 - s] += 1;
    a[9 - s] -= 1;
    a[r - 1] += 1;
    a[r] -= 1;
#if MUTANT_ID == 1
    /* Mutant 1: corrupt adj[0] by +1 on (r=1, s=8) */
    if (r == 1 && s == 8) a[0] += 1;
#endif
}

static bool kap_step_asm(const uint32_t h[10], uint32_t out[10]) {
    uint32_t width = 0;
    for (int i = 0; i < 10; ++i) width += h[i];
    uint32_t p = width % 2;
    uint32_t C[10] = {0};
    kap_eval_C_asm(h, C);
#if MUTANT_ID == 2
    /* Mutant 2: drop C[3] by 1 when positive */
    if (C[3] > 0) C[3] -= 1;
#endif
    uint32_t m = C[0];
    uint32_t c[10];
    c[0] = m - C[1];
    for (int d = 1; d <= 8; ++d) c[d] = C[d] - C[d + 1];
    c[9] = C[9];

    int r = 0, s = 0;
    for (int d = 1; d <= 9; ++d) {
        if (c[d] > 0) {
            if (r == 0) r = d;
            s = d;
        }
    }
#if MUTANT_ID == 3
    /* Mutant 3: omit (r=1,s=1,c1=1) guard */
    if (r == 0) return false;
#else
    if (r == 0 || (r == 1 && s == 1 && c[1] == 1)) return false;
#endif
    int32_t a[10];
    adj_rs(r, s, a);
    int32_t base[10] = {
        (int32_t)c[9],
        (int32_t)(c[1] + c[8]),
        (int32_t)(c[2] + c[7]),
        (int32_t)(c[3] + c[6]),
        (int32_t)(c[4] + c[5]),
        (int32_t)(c[4] + c[5]),
        (int32_t)(c[3] + c[6]),
        (int32_t)(c[2] + c[7]),
        (int32_t)(c[1] + c[8]),
        (int32_t)(c[9] + 2 * c[0] + p)
    };
    for (int i = 0; i < 10; ++i) {
        int32_t v = base[i] + a[i];
        if (v < 0) return false;
        out[i] = (uint32_t)v;
    }
    return true;
}

static void kap_int_direct(uint64_t x, int width, uint32_t out[10]) {
    uint8_t ds[20];
    uint64_t v = x;
    for (int i = 0; i < width; ++i) {
        ds[i] = (uint8_t)(v % 10);
        v /= 10;
    }
    for (int i = 1; i < width; ++i) {
        uint8_t key = ds[i];
        int j = i - 1;
        while (j >= 0 && ds[j] > key) {
            ds[j + 1] = ds[j];
            j--;
        }
        ds[j + 1] = key;
    }
    uint64_t asc = 0, desc = 0;
    for (int i = 0; i < width; ++i) asc = asc * 10 + ds[i];
    for (int i = width - 1; i >= 0; --i) desc = desc * 10 + ds[i];
    uint64_t diff = desc - asc;
    memset(out, 0, 10 * sizeof(uint32_t));
    for (int i = 0; i < width; ++i) {
        out[diff % 10] += 1;
        diff /= 10;
    }
}

static bool hist_eq(const uint32_t a[10], const uint32_t b[10]) {
    return memcmp(a, b, 10 * sizeof(uint32_t)) == 0;
}

/* Verbatim 24-vertex graphR from proofs/mo-474314.lean */
static const int ADJ_R[24][7] = {
    {1, 2, 10, 12, 14, 18, 22}, {0, 2, 12, 13, 14, 20, 23}, {0, 1, 18, 20, 21, 22, 23},
    {4, 5, 7, 11, 15, 17, 19}, {3, 5, 6, 9, 15, 16, 17}, {3, 4, 6, 7, 8, 9, 11},
    {4, 5, 7, 8, 9, 10, 12}, {3, 5, 6, 8, 11, 13, 14}, {5, 6, 7, 10, 12, 13, 14},
    {4, 5, 6, 10, 15, 16, 18}, {0, 6, 8, 9, 12, 16, 18}, {3, 5, 7, 13, 17, 19, 20},
    {0, 1, 6, 8, 10, 14, 18}, {1, 7, 8, 11, 14, 19, 20}, {0, 1, 7, 8, 12, 13, 20},
    {3, 4, 9, 16, 17, 21, 22}, {4, 9, 10, 15, 18, 21, 22}, {3, 4, 11, 15, 19, 21, 23},
    {0, 2, 9, 10, 12, 16, 22}, {3, 11, 13, 17, 20, 21, 23}, {1, 2, 11, 13, 14, 19, 23},
    {2, 15, 16, 17, 19, 22, 23}, {0, 2, 15, 16, 18, 21, 23}, {1, 2, 17, 19, 20, 21, 22}
};

static bool verify_mo474314_cut3(void) {
    bool g[48][48];
    memset(g, 0, sizeof(g));
    for (int u = 0; u < 24; ++u) {
        for (int i = 0; i < 7; ++i) {
            int v = ADJ_R[u][i];
            g[u][v] = true;
            g[24 + u][24 + v] = true;
        }
    }
    for (int u = 0; u < 3; ++u) {
        for (int v = 3; v < 6; ++v) {
            g[u][24 + v] = true;
            g[24 + v][u] = true;
        }
    }
#if MUTANT_ID == 4
    /* Mutant 4: sneak an illegal extra bridge edge (inl 6, inr 6) */
    g[6][30] = true;
    g[30][6] = true;
#endif
    /* BFS from inl 6 (=6) avoiding cut3 = {0, 1, 2} */
    bool vis[48] = {false};
    int q[48], qh = 0, qt = 0;
    vis[0] = vis[1] = vis[2] = true;
    vis[6] = true;
    q[qt++] = 6;
    while (qh < qt) {
        int u = q[qh++];
        for (int v = 0; v < 48; ++v) {
            if (g[u][v] && !vis[v]) {
                vis[v] = true;
                q[qt++] = v;
            }
        }
    }
    return !vis[30]; /* inr 6 (=30) MUST be unreachable! */
}

int main(void) {
    /* 1. 100,000-case randomized fuzzer comparing ASM vs C11 ref vs direct integer subtraction */
    uint64_t rng = 0xD0A1B2C3E4F52026ULL;
    uint64_t fuzzed = 0;
    uint64_t asm_vs_ref_mismatches = 0;
    uint64_t asm_vs_int_mismatches = 0;

    for (int width = 2; width <= 18; ++width) {
        uint64_t pow10 = 1;
        for (int i = 0; i < width; ++i) pow10 *= 10;
        int samples = (width <= 17) ? 6000 : 4000;
        for (int s = 0; s < samples; ++s) {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            uint64_t x = rng % pow10;
            uint32_t h[10] = {0};
            uint64_t tmp = x;
            for (int i = 0; i < width; ++i) {
                h[tmp % 10] += 1;
                tmp /= 10;
            }
            uint32_t c_asm[10] = {0}, c_ref[10] = {0};
            kap_eval_C_asm(h, c_asm);
            kap_eval_C_ref(h, c_ref);
            if (!hist_eq(c_asm, c_ref)) asm_vs_ref_mismatches++;

            uint32_t direct[10], got[10];
            kap_int_direct(x, width, direct);
            bool ok = kap_step_asm(h, got);
            if (!ok) {
                bool is_zero = (direct[0] == (uint32_t)width);
                bool is_drop = (direct[0] == 1 && direct[9] == (uint32_t)(width - 1));
                if (!is_zero && !is_drop) {
                    asm_vs_int_mismatches++;
                }
            } else {
                if (!hist_eq(got, direct)) asm_vs_int_mismatches++;
            }
            fuzzed++;
        }
    }

    /* 2. Verify specific r=1,s=1,c1=1 guard edge case (e.g. 100 -> 100-001=099, width drops!) */
    uint32_t h_edge[10] = {2, 1, 0, 0, 0, 0, 0, 0, 0, 0}; /* "100" */
    uint32_t out_edge[10];
    bool edge_guard_ok = !kap_step_asm(h_edge, out_edge);

    /* 3. Verify all 6 five-cycle families (k=0..5, t=0..5), unbalanced 3-cycles, and 7-cycles via ASM */
    const uint32_t five_bases[6][10] = {
        {0, 1, 1, 1, 2, 2, 1, 1, 1, 1},
        {0, 1, 2, 1, 2, 2, 1, 2, 1, 1},
        {0, 2, 0, 2, 2, 2, 2, 1, 0, 2},
        {0, 2, 1, 2, 2, 2, 2, 2, 0, 2},
        {0, 2, 2, 1, 2, 2, 1, 2, 2, 1},
        {0, 3, 1, 2, 2, 2, 2, 2, 1, 2}
    };
    int five_ok = 0;
    for (int f = 0; f < 6; ++f) {
        for (uint32_t k = 0; k < 6; ++k) {
            for (uint32_t t = 0; t < 6; ++t) {
                uint32_t h0[10], cur[10], nxt[10];
                for (int d = 0; d < 10; ++d) {
                    h0[d] = five_bases[f][d] + (d >= 1 ? k : 0) + ((d == 3 || d == 6) ? t : 0);
                }
#if MUTANT_ID == 5
                /* Mutant 5: perturb h0[4] by +1 on family 0, k=0, t=0 */
                if (f == 0 && k == 0 && t == 0) h0[4] += 1;
#endif
                memcpy(cur, h0, sizeof(h0));
                bool min_per = true;
                for (int step = 1; step <= 5; ++step) {
                    if (!kap_step_asm(cur, nxt)) { min_per = false; break; }
                    memcpy(cur, nxt, sizeof(cur));
                    if (step < 5 && hist_eq(cur, h0)) min_per = false;
                }
                if (min_per && hist_eq(cur, h0)) five_ok++;
            }
        }
    }

    int unbal3_ok = 0;
    for (uint32_t a = 0; a < 6; ++a) {
        for (uint32_t b = 0; b < 6; ++b) {
            for (uint32_t c = 0; c < 6; ++c) {
                uint32_t h0[10] = {1, a, 0, b + 1, c + 2, c + 1, b + 2, 0, a + 1, 0};
#if MUTANT_ID == 6
                /* Mutant 6: force balanced h4=h5 on a=b=c=0 */
                if (a == 0 && b == 0 && c == 0) h0[5] = h0[4];
#endif
                uint32_t h1[10], h2[10], h3[10];
                if (kap_step_asm(h0, h1) && kap_step_asm(h1, h2) && kap_step_asm(h2, h3) &&
                    !hist_eq(h1, h0) && !hist_eq(h2, h0) && hist_eq(h3, h0) && h0[4] != h0[5]) {
                    unbal3_ok++;
                }
            }
        }
    }

    int seven_ok = 0;
    for (uint32_t t = 0; t < 20; ++t) {
        uint32_t h0[10] = {0, 0, 1, t, 2, 1, t + 2, 0, 0, 0};
        uint32_t cur[10], nxt[10];
        memcpy(cur, h0, sizeof(h0));
        bool ok = true;
        for (int step = 1; step <= 7; ++step) {
            if (!kap_step_asm(cur, nxt)) { ok = false; break; }
            memcpy(cur, nxt, sizeof(cur));
            if (step < 7 && hist_eq(cur, h0)) ok = false;
        }
        if (ok && hist_eq(cur, h0)) seven_ok++;
    }

    bool cut3_ok = verify_mo474314_cut3();

    bool all_ok = (asm_vs_ref_mismatches == 0) && (asm_vs_int_mismatches == 0) &&
                  edge_guard_ok && (five_ok == 216) && (unbal3_ok == 216) &&
                  (seven_ok == 20) && cut3_ok;

    printf("{\n"
           "  \"oracle\": \"iso-c11-x86_64-nasm-asm\",\n"
           "  \"mutant_id\": %d,\n"
           "  \"fuzzed_int_cases\": %llu,\n"
           "  \"asm_vs_c11_ref_mismatches\": %llu,\n"
           "  \"asm_vs_direct_int_mismatches\": %llu,\n"
           "  \"edge_guard_r1_s1_c1_ok\": %s,\n"
           "  \"five_cycle_family_checks\": %d,\n"
           "  \"unbalanced_3cycle_checks\": %d,\n"
           "  \"seven_cycle_checks\": %d,\n"
           "  \"mo474314_cut3_separates\": %s,\n"
           "  \"all_passed\": %s\n"
           "}\n",
           MUTANT_ID,
           (unsigned long long)fuzzed,
           (unsigned long long)asm_vs_ref_mismatches,
           (unsigned long long)asm_vs_int_mismatches,
           edge_guard_ok ? "true" : "false",
           five_ok,
           unbal3_ok,
           seven_ok,
           cut3_ok ? "true" : "false",
           all_ok ? "true" : "false");

    return all_ok ? 0 : 1;
}
