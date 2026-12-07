/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Independent ISO C11 + Hand-Written x86-64 NASM Assembly Verification Oracle
 * Compile:
 *   nasm -f win64 asm/spectral_kernels.asm -o asm/spectral_kernels.obj
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic c/atlas_oracle.c asm/spectral_kernels.obj -o c/atlas_oracle.exe
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t asm_zhang_hurwitz_boundary(int64_t R, int64_t u, int64_t y);
extern uint64_t asm_gf2_sym_rank(uint64_t m, uint64_t upper_mask);
extern uint64_t asm_fnv1a_step(uint64_t h, uint64_t val);

static uint64_t g_digest = 0xcbf29ce484222325ULL;

static void feed_i64(int64_t v) {
    /* Cross-verify C11 FNV-1a step against x86-64 ASM step */
    uint64_t u = (uint64_t)v;
    uint64_t hc = g_digest;
    for (int b = 0; b < 8; ++b) {
        hc ^= (u >> (8 * b)) & 0xffULL;
        hc *= 0x100000001b3ULL;
    }
    uint64_t ha = asm_fnv1a_step(g_digest, u);
    if (hc != ha) {
        fprintf(stderr, "FATAL: ASM/C11 FNV-1a mismatch!\n");
        exit(2);
    }
    g_digest = ha;
}

/* ---- Link 1: Exact Hurwitz minors & 4-vertex digraph census ---- */
static int64_t det_small(int n, int64_t mat[10][10]) {
    if (n == 0) return 1;
    if (n == 1) return mat[0][0];
    int64_t acc = 0;
    for (int c = 0; c < n; ++c) {
        if (mat[0][c] == 0) continue;
        int64_t sub[10][10];
        for (int r = 1; r < n; ++r) {
            int sc = 0;
            for (int j = 0; j < n; ++j) {
                if (j == c) continue;
                sub[r - 1][sc++] = mat[r][j];
            }
        }
        int64_t sign = (c % 2 == 0) ? 1 : -1;
        acc += sign * mat[0][c] * det_small(n - 1, sub);
    }
    return acc;
}

static int64_t hurwitz_minor(const int64_t *high, int len, int k) {
    int64_t mat[10][10];
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            int idx = 2 * i + 1 - j;
            mat[i][j] = (idx >= 0 && idx < len) ? high[idx] : 0;
        }
    }
    return det_small(k, mat);
}

static bool is_strongly_connected_4(int adj[4][4]) {
    for (int s = 0; s < 4; ++s) {
        bool vis[4] = {false, false, false, false};
        vis[s] = true;
        for (int iter = 0; iter < 4; ++iter) {
            for (int u = 0; u < 4; ++u) {
                if (!vis[u]) continue;
                for (int v = 0; v < 4; ++v) {
                    if (adj[v][u]) vis[v] = true;
                }
            }
        }
        for (int v = 0; v < 4; ++v) if (!vis[v]) return false;
    }
    return true;
}

/* ---- Link 3: Finite-field arithmetic over F_p (prime) & F_4 ---- */
static int gf_add(int q, int a, int b) {
    if (q == 4) return a ^ b;
    return (a + b) % q;
}

static int gf_sub(int q, int a, int b) {
    if (q == 4) return a ^ b;
    return (a - b + q) % q;
}

static int gf_mul(int q, int a, int b) {
    if (q == 4) {
        static const int T[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
        return T[a][b];
    }
    return (a * b) % q;
}

static int gf_inv(int q, int a) {
    if (q == 4) {
        static const int I[4] = {0, 1, 3, 2};
        return I[a];
    }
    for (int b = 1; b < q; ++b) if ((a * b) % q == 1) return b;
    return 0;
}

static int gf_rank_c(int q, int m, int mat[5][5]) {
    int a[5][5];
    memcpy(a, mat, sizeof(a));
    int rk = 0;
    for (int col = 0; col < m && rk < m; ++col) {
        int piv = -1;
        for (int r = rk; r < m; ++r) {
            if (a[r][col] != 0) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int j = col; j < m; ++j) {
                int tmp = a[rk][j]; a[rk][j] = a[piv][j]; a[piv][j] = tmp;
            }
        }
        int inv = gf_inv(q, a[rk][col]);
        for (int r = rk + 1; r < m; ++r) {
            if (a[r][col] == 0) continue;
            int fac = gf_mul(q, a[r][col], inv);
            for (int j = col; j < m; ++j) {
                a[r][j] = gf_sub(q, a[r][j], gf_mul(q, fac, a[rk][j]));
            }
        }
        rk++;
    }
    return rk;
}

/* ---- Link 5: Exact reduced rational arithmetic (int64) ---- */
typedef struct { int64_t n, d; } Rat;

static int64_t i64_gcd(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { int64_t t = a % b; a = b; b = t; }
    return a == 0 ? 1 : a;
}

static Rat rat_mk(int64_t n, int64_t d) {
    if (d < 0) { n = -n; d = -d; }
    int64_t g = i64_gcd(n, d);
    Rat r = { n / g, d / g };
    return r;
}
static Rat rat_add(Rat a, Rat b) { return rat_mk(a.n * b.d + b.n * a.d, a.d * b.d); }
static Rat rat_sub(Rat a, Rat b) { return rat_mk(a.n * b.d - b.n * a.d, a.d * b.d); }
static Rat rat_mul(Rat a, Rat b) { return rat_mk(a.n * b.n, a.d * b.d); }
static Rat rat_div(Rat a, Rat b) { return rat_mk(a.n * b.d, a.d * b.n); }

typedef struct { int x1, x2, x3; Rat p; } Atom;

static Rat pmf_mass(const Atom *atoms, int natoms, int proj, int k) {
    Rat s = rat_mk(0, 1);
    for (int i = 0; i < natoms; ++i) {
        int v = (proj == 0) ? atoms[i].x1
              : (proj == 1) ? atoms[i].x2
              : (proj == 2) ? atoms[i].x3
              : (atoms[i].x1 + atoms[i].x2 + atoms[i].x3);
        if (v == k) s = rat_add(s, atoms[i].p);
    }
    return s;
}

static void compute_mo217457(const Atom *atoms, int natoms, Rat alpha[8], Rat beta[8]) {
    Rat b0 = pmf_mass(atoms, natoms, 1, 0);
    Rat c0 = pmf_mass(atoms, natoms, 2, 0);
    Rat c1 = pmf_mass(atoms, natoms, 2, 1);
    Rat s0 = pmf_mass(atoms, natoms, 3, 0);
    alpha[0] = rat_mk(1, 1);
    alpha[1] = rat_mk(0, 1);
    alpha[2] = rat_div(rat_mk(-1, 1), rat_mul(b0, c0));
    beta[0] = rat_mk(0, 1);
    beta[1] = rat_mk(1, 1);
    beta[2] = rat_sub(rat_sub(rat_mk(0, 1), rat_div(c1, c0)), rat_div(rat_mk(1, 1), b0));
    for (int m = 3; m < 8; ++m) {
        int n = m - 3;
        Rat ca = rat_mk(0, 1), cb = rat_mk(0, 1);
        for (int k = 0; k < n + 2; ++k) {
            Rat sk = pmf_mass(atoms, natoms, 3, k + 1);
            ca = rat_add(ca, rat_mul(sk, alpha[n + 2 - k]));
            cb = rat_add(cb, rat_mul(sk, beta[n + 2 - k]));
        }
        Rat fa = rat_sub(rat_mk(0, 1), pmf_mass(atoms, natoms, 0, m - 2));
        Rat absum = rat_mk(0, 1);
        for (int k = 0; k < m; ++k) {
            absum = rat_add(absum, rat_mul(pmf_mass(atoms, natoms, 0, k), pmf_mass(atoms, natoms, 1, m - 1 - k)));
        }
        Rat fb = rat_add(rat_mul(fa, c0), rat_mul(c0, absum));
        alpha[m] = rat_div(rat_sub(rat_add(alpha[n], fa), ca), s0);
        beta[m]  = rat_div(rat_sub(rat_add(beta[n], fb), cb), s0);
    }
}

/* ---- Link 6: 5-mode lexer automaton ---- */
enum { T_PLAIN, T_BANNED, T_SD, T_DS, T_DD, T_NL, T_DQ, T_SQ, T_DO, T_DC };

static int naive_strip_banned(const int *ts, int n) {
    int mode = 0; /* 0 normal, 1 delim, 2 str, 3 line, >=4 block(depth=mode-4) */
    int banned = 0;
    for (int i = 0; i < n; ++i) {
        int t = ts[i];
        if (mode == 0) {
            if (t == T_DO) mode = 1;
            else if (t == T_DQ) mode = 2;
            else if (t == T_DD) mode = 3;
            else if (t == T_SD) mode = 4;
            else if (t == T_BANNED) banned++;
        } else if (mode == 1) {
            if (t == T_DC) mode = 0;
        } else if (mode == 2) {
            if (t == T_DQ) mode = 0;
        } else if (mode == 3) {
            if (t == T_NL) mode = 0;
        } else {
            if (t == T_SD) mode++;
            else if (t == T_DS) mode = (mode == 4) ? 0 : (mode - 1);
        }
    }
    return banned;
}

static int complete_strip_run(const int *ts, int n, int *out_len, int *out_banned) {
    int mode = 0; /* 0 normal, 1 delim, 2 str, 3 char0, 4 char1, 5 line, >=6 block(depth=mode-6) */
    int len = 0, banned = 0;
    for (int i = 0; i < n; ++i) {
        int t = ts[i];
        if (mode == 0) {
            if (t == T_DO) { mode = 1; len++; }
            else if (t == T_DQ) { mode = 2; len++; }
            else if (t == T_SQ) { mode = 3; len++; }
            else if (t == T_DD) mode = 5;
            else if (t == T_SD) mode = 6;
            else { len++; if (t == T_BANNED) banned++; }
        } else if (mode == 1) {
            len++; if (t == T_DC) mode = 0;
        } else if (mode == 2) {
            len++; if (t == T_DQ) mode = 0;
        } else if (mode == 3) {
            len++; mode = 4;
        } else if (mode == 4) {
            if (t != T_SQ) return 0;
            len++; mode = 0;
        } else if (mode == 5) {
            if (t == T_NL) { len++; mode = 0; }
        } else {
            if (t == T_SD) mode++;
            else if (t == T_DS) mode = (mode == 6) ? 0 : (mode - 1);
        }
    }
    if (mode != 0 && mode != 5) return 0;
    *out_len = len;
    *out_banned = banned;
    return 1;
}

static int prooflen_nodelim_len(const int *ts, int n) {
    int depth = 0, in_line = 0, len = 0;
    for (int i = 0; i < n; ++i) {
        int t = ts[i];
        if (depth > 0) {
            if (t == T_SD) depth++;
            else if (t == T_DS) depth--;
        } else if (in_line) {
            if (t == T_NL) { in_line = 0; len++; }
        } else {
            if (t == T_SD) depth = 1;
            else if (t == T_DD) in_line = 1;
            else len++;
        }
    }
    return len;
}

int main(void) {
    /* ==== LINK 1 ==== */
    int64_t h1 = asm_zhang_hurwitz_boundary(5, 2, 4);
    int64_t h2 = asm_zhang_hurwitz_boundary(5, 8, 4);
    int64_t h3 = asm_zhang_hurwitz_boundary(1, 1, 1);
    if (!(h1 > 0 && h2 < 0 && h3 == 0)) { fprintf(stderr, "Link1 Hurwitz fail\n"); return 1; }
    feed_i64(h1); feed_i64(h2); feed_i64(h3);

    /* Cross-verify ASM Hurwitz kernel against C formula across 2000 triples */
    for (int64_t R = 1; R <= 10; ++R) {
        for (int64_t u = -5; u <= 14; ++u) {
            for (int64_t y = -4; y <= 5; ++y) {
                int64_t cval = (3*u*u + R*R)*(y*y) - (u*u)*((R+u)*(R+u));
                if (asm_zhang_hurwitz_boundary(R, u, y) != cval) {
                    fprintf(stderr, "ASM Hurwitz mismatch!\n"); return 2;
                }
            }
        }
    }

    static const int64_t r2h[3] = {1, 3, 4};
    static const int64_t r3h[5] = {1, 5, 10, 12, 9};
    static const int64_t r4h[7] = {1, 7, 21, 35, 36, 28, 16};
    static const int64_t r5h[9] = {1, 9, 36, 84, 126, 125, 85, 50, 25};
    int64_t hm_vals[12] = {
        hurwitz_minor(r2h, 3, 1), hurwitz_minor(r2h, 3, 2),
        hurwitz_minor(r3h, 5, 1), hurwitz_minor(r3h, 5, 2),
        hurwitz_minor(r3h, 5, 3), hurwitz_minor(r3h, 5, 4),
        hurwitz_minor(r4h, 7, 4), hurwitz_minor(r4h, 7, 5), hurwitz_minor(r4h, 7, 6),
        hurwitz_minor(r5h, 9, 6), hurwitz_minor(r5h, 9, 7), hurwitz_minor(r5h, 9, 8)
    };
    if (hm_vals[10] != -19411405625LL || hm_vals[11] != -485285140625LL) {
        fprintf(stderr, "Link1 C5 Hurwitz mismatch\n"); return 1;
    }
    for (int i = 0; i < 12; ++i) feed_i64(hm_vals[i]);

    /* Enumerate all 4096 loopless 4-vertex digraphs */
    int total_d4 = 0, reg1_d4 = 0, sc_reg1_d4 = 0, euler_d4 = 0;
    for (int mask = 0; mask < 4096; ++mask) {
        int adj[4][4] = {{0}};
        int bit = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                if (i != j) adj[i][j] = (mask >> (bit++)) & 1;
        total_d4++;
        int rs[4] = {0}, cs[4] = {0};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) { rs[i] += adj[i][j]; cs[j] += adj[i][j]; }
        bool is_euler = true, is_reg1 = true;
        for (int i = 0; i < 4; ++i) {
            if (rs[i] != cs[i]) is_euler = false;
            if (rs[i] != 1 || cs[i] != 1) is_reg1 = false;
        }
        if (is_euler) euler_d4++;
        if (is_reg1) {
            reg1_d4++;
            if (is_strongly_connected_4(adj)) sc_reg1_d4++;
        }
    }
    feed_i64(total_d4); feed_i64(reg1_d4); feed_i64(sc_reg1_d4);

    /* ==== LINK 2 ==== */
    for (int64_t k = 1; k <= 10; ++k) {
        int64_t x0 = k + 1, x1 = 2;
        int64_t qf = x0 * (1 * x0 - 1 * x1) + x1 * (-k * x0 + k * x1);
        if (qf != -((k - 1) * (k - 1))) { fprintf(stderr, "Link2 quadForm fail\n"); return 1; }
        feed_i64(qf);
    }
    feed_i64(euler_d4);
    feed_i64(0); feed_i64(1); feed_i64(0);

    /* ==== LINK 3: Exhaustive finite-field symmetric matrix rank-trace census ==== */
    static const int CASES[][2] = {
        {2,1},{2,2},{2,3},{2,4},{2,5},
        {3,1},{3,2},{3,3},{3,4},
        {4,1},{4,2},{4,3},
        {5,1},{5,2},{5,3},
        {7,1},{7,2},{7,3}
    };
    int ncases = (int)(sizeof(CASES) / sizeof(CASES[0]));
    uint64_t total_sym_mats = 0;
    uint64_t asm_gf2_checked = 0;
    for (int ci = 0; ci < ncases; ++ci) {
        int q = CASES[ci][0], m = CASES[ci][1];
        int nvars = m * (m + 1) / 2;
        uint64_t total = 1;
        for (int k = 0; k < nvars; ++k) total *= (uint64_t)q;
        total_sym_mats += total;
        int64_t s0[6] = {0}, s1[6] = {0};
        for (uint64_t code = 0; code < total; ++code) {
            int mat[5][5] = {{0}};
            uint64_t tmp = code;
            int tr = 0;
            for (int i = 0; i < m; ++i) {
                for (int j = i; j < m; ++j) {
                    int v = (int)(tmp % (uint64_t)q);
                    tmp /= (uint64_t)q;
                    mat[i][j] = v;
                    mat[j][i] = v;
                    if (i == j) tr = gf_add(q, tr, v);
                }
            }
            int rk = gf_rank_c(q, m, mat);
            if (q == 2) {
                uint64_t ark = asm_gf2_sym_rank((uint64_t)m, code);
                if ((int)ark != rk) {
                    fprintf(stderr, "ASM GF(2) rank mismatch at m=%d code=%" PRIu64 ": asm=%" PRIu64 " c=%d\n", m, code, ark, rk);
                    return 2;
                }
                asm_gf2_checked++;
            }
            if (tr == 0) s0[rk]++;
            else if (tr == 1) s1[rk]++;
        }
        for (int t = 0; t <= m; ++t) {
            feed_i64(s0[t]);
            feed_i64(s1[t]);
        }
    }

    /* ==== LINK 4 ==== */
    for (int64_t a = 1; a <= 3; ++a) {
        for (int64_t b = 1; b <= 2; ++b) {
            for (int64_t x = 1; x <= 3; ++x) {
                int64_t D = 1 + a * a * x * x;
                int64_t drho_x = 2 * a * a * x;
                int64_t vy = b * D;
                int64_t dvy_x = -2 * a * a * b * x;
                int64_t curl_z = drho_x * vy + D * dvy_x;
                int64_t dot_v_grad = 0 * drho_x + vy * 0 + 0 * 0;
                if (curl_z != 0 || dot_v_grad != 0) { fprintf(stderr, "Link4 fail\n"); return 1; }
                feed_i64(D); feed_i64(curl_z); feed_i64(dot_v_grad);
            }
        }
    }

    /* ==== LINK 5 ==== */
    Atom nondeg[3] = {
        {0, 0, 0, rat_mk(1, 2)},
        {1, 1, 1, rat_mk(1, 3)},
        {1, 0, 0, rat_mk(1, 6)}
    };
    Rat a5[8], b5[8];
    compute_mo217457(nondeg, 3, a5, b5);
    for (int n = 0; n <= 3; ++n) {
        Rat d = rat_sub(rat_mul(a5[n], b5[n + 1]), rat_mul(b5[n], a5[n + 1]));
        feed_i64(d.n); feed_i64(d.d);
    }
    for (int n = 0; n <= 2; ++n) {
        Rat d = rat_sub(rat_mul(a5[n], b5[n + 2]), rat_mul(b5[n], a5[n + 2]));
        feed_i64(d.n); feed_i64(d.d);
    }
    Atom indep[8];
    for (int mask = 0; mask < 8; ++mask) {
        indep[mask].x1 = (mask >> 2) & 1;
        indep[mask].x2 = (mask >> 1) & 1;
        indep[mask].x3 = mask & 1;
        indep[mask].p = rat_mk(1, 8);
    }
    compute_mo217457(indep, 8, a5, b5);
    for (int n = 0; n <= 4; ++n) {
        Rat d = rat_sub(rat_mul(a5[n], b5[n + 1]), rat_mul(b5[n], a5[n + 1]));
        feed_i64(d.n); feed_i64(d.d);
    }
    for (int n = 0; n <= 3; ++n) {
        Rat d = rat_sub(rat_mul(a5[n], b5[n + 2]), rat_mul(b5[n], a5[n + 2]));
        feed_i64(d.n); feed_i64(d.d);
    }

    /* ==== LINK 6 ==== */
    int desync[14] = {T_SQ, T_DO, T_SQ, T_SD, T_NL, T_DS, T_DD, T_DC, T_SD, T_NL, T_BANNED, T_NL, T_DD, T_DS};
    int nb = naive_strip_banned(desync, 14);
    int clen = 0, cb = 0;
    if (!complete_strip_run(desync, 14, &clen, &cb) || nb != 0 || cb != 1) {
        fprintf(stderr, "Link6 desync fail\n"); return 1;
    }
    feed_i64(nb); feed_i64(cb);
    static const int SPOOF_NS[5] = {0, 1, 5, 10, 100};
    for (int si = 0; si < 5; ++si) {
        int N = SPOOF_NS[si];
        int buf[120];
        buf[0] = T_DO; buf[1] = T_SD; buf[2] = T_DC;
        for (int k = 0; k < N; ++k) buf[3 + k] = T_PLAIN;
        int slen = 0, sb = 0;
        if (!complete_strip_run(buf, N + 3, &slen, &sb)) { fprintf(stderr, "Link6 spoof fail\n"); return 1; }
        int plen = prooflen_nodelim_len(buf, N + 3);
        if (slen != N + 3 || plen != 1) { fprintf(stderr, "Link6 spoof len fail\n"); return 1; }
        feed_i64(slen); feed_i64(plen);
    }

    printf("{\n");
    printf("  \"engine\": \"ISO C11 + Hand-Written x86-64 NASM Assembly (Win64 ABI)\",\n");
    printf("  \"status\": \"PASS\",\n");
    printf("  \"total_sym_matrices_enumerated\": %" PRIu64 ",\n", total_sym_mats);
    printf("  \"asm_gf2_matrices_cross_checked\": %" PRIu64 ",\n", asm_gf2_checked);
    printf("  \"loopless_4v_digraphs\": %d,\n", total_d4);
    printf("  \"eulerian_4v_digraphs\": %d,\n", euler_d4);
    printf("  \"reg1_4v_digraphs\": %d,\n", reg1_d4);
    printf("  \"strongly_connected_reg1_4v\": %d,\n", sc_reg1_d4);
    printf("  \"c5_hurwitz_H7\": %" PRId64 ",\n", hm_vals[10]);
    printf("  \"c5_hurwitz_H8\": %" PRId64 ",\n", hm_vals[11]);
    printf("  \"canonical_fnv1a64\": \"%016" PRIx64 "\"\n", g_digest);
    printf("}\n");
    return 0;
}
