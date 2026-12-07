/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Independent ISO C11 differential verification oracle (`-std=c11 -O2 -Wall -Wextra -Werror`).
 */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static int64_t abs_i64(int64_t x) { return x < 0 ? -x : x; }

static int64_t gcd_i64(int64_t a, int64_t b) {
    uint64_t ua = (uint64_t)abs_i64(a);
    uint64_t ub = (uint64_t)abs_i64(b);
    uint64_t g = gcd_u64(ua, ub);
    return g == 0 ? 1 : (int64_t)g;
}

typedef struct {
    int64_t num;
    int64_t den;
} Rat;

static Rat rat_new(int64_t n, int64_t d) {
    if (d < 0) {
        n = -n;
        d = -d;
    }
    int64_t g = gcd_i64(n, d);
    Rat r = {n / g, d / g};
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    return rat_new(a.num * b.den + b.num * a.den, a.den * b.den);
}
static Rat rat_sub(Rat a, Rat b) {
    return rat_new(a.num * b.den - b.num * a.den, a.den * b.den);
}
static Rat rat_mul(Rat a, Rat b) { return rat_new(a.num * b.num, a.den * b.den); }
static Rat rat_div(Rat a, Rat b) { return rat_new(a.num * b.den, a.den * b.num); }
static bool rat_eq(Rat a, Rat b) { return a.num == b.num && a.den == b.den; }

/* 1. MO-107437: C_4 eigenvector check and cycle phase transition */
static bool verify_c4_eigenvector(void) {
    const int64_t vr[8] = {0, 1, 0, -1, 1, 0, -1, 0};
    const int64_t vi[8] = {-1, 0, 1, 0, 0, 1, 0, -1};
    int64_t mr[8], mi[8];
    for (int i = 0; i < 4; ++i) {
        int prev = (i + 3) % 4;
        mr[i] = (vr[i] - vr[prev]) - vr[prev + 4];
        mi[i] = (vi[i] - vi[prev]) - vi[prev + 4];
        mr[i + 4] = (vr[prev] - vr[i]) + vr[i + 4];
        mi[i + 4] = (vi[prev] - vi[i]) + vi[i + 4];
    }
    for (int i = 0; i < 8; ++i) {
        if (mr[i] != -vi[i] || mi[i] != vr[i]) {
            return false;
        }
    }
    return true;
}

static double cycle_min_re(int n) {
    double best = 1e30;
    for (int k = 1; k < n; ++k) {
        double th = 2.0 * M_PI * (double)k / (double)n;
        double c = cos(th);
        double s = sin(th);
        double dr = 4.0 * c - 3.0 * (c * c - s * s);
        double di = 4.0 * s - 3.0 * (2.0 * c * s);
        double r = sqrt(dr * dr + di * di);
        double sr = sqrt(fmax(0.0, 0.5 * (r + dr)));
        double re1 = 0.5 * ((2.0 - c) + sr);
        double re2 = 0.5 * ((2.0 - c) - sr);
        if (re1 < best) best = re1;
        if (re2 < best) best = re2;
    }
    return best;
}

/* 2. MO-298064: Symmetric matrices over F_p */
static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t m) {
    uint64_t acc = 1 % m;
    base %= m;
    while (exp > 0) {
        if (exp & 1U) acc = (acc * base) % m;
        base = (base * base) % m;
        exp >>= 1U;
    }
    return acc;
}

static uint64_t count_sym2_mod(uint64_t p, int target_rank, uint64_t tr) {
    tr %= p;
    uint64_t cnt = 0;
    for (uint64_t a = 0; a < p; ++a) {
        uint64_t d = (tr + p - a) % p;
        for (uint64_t b = 0; b < p; ++b) {
            int rk = 0;
            if (a != 0 || b != 0 || d != 0) {
                uint64_t det = ((a * d) % p + p - (b * b) % p) % p;
                rk = (det == 0) ? 1 : 2;
            }
            if (rk == target_rank) cnt++;
        }
    }
    return cnt;
}

static int rank3_mod(uint64_t m[3][3], uint64_t p) {
    int rk = 0;
    int row = 0;
    for (int col = 0; col < 3; ++col) {
        int piv = -1;
        for (int r = row; r < 3; ++r) {
            if (m[r][col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv >= 0) {
            if (piv != row) {
                for (int c = 0; c < 3; ++c) {
                    uint64_t tmp = m[row][c];
                    m[row][c] = m[piv][c];
                    m[piv][c] = tmp;
                }
            }
            uint64_t inv = mod_pow(m[row][col], p - 2, p);
            for (int c = col; c < 3; ++c) m[row][c] = (m[row][c] * inv) % p;
            for (int r = 0; r < 3; ++r) {
                if (r != row && m[r][col] != 0) {
                    uint64_t f = m[r][col];
                    for (int c = col; c < 3; ++c) {
                        uint64_t sub = (f * m[row][c]) % p;
                        m[r][c] = (m[r][c] + p - sub) % p;
                    }
                }
            }
            rk++;
            row++;
        }
    }
    return rk;
}

static uint64_t count_sym3_mod(uint64_t p, int target_rank, uint64_t tr) {
    tr %= p;
    uint64_t cnt = 0;
    for (uint64_t a00 = 0; a00 < p; ++a00) {
        for (uint64_t a11 = 0; a11 < p; ++a11) {
            uint64_t a22 = (tr + 2 * p - a00 - a11) % p;
            for (uint64_t a01 = 0; a01 < p; ++a01) {
                for (uint64_t a02 = 0; a02 < p; ++a02) {
                    for (uint64_t a12 = 0; a12 < p; ++a12) {
                        uint64_t mat[3][3] = {
                            {a00, a01, a02},
                            {a01, a11, a12},
                            {a02, a12, a22},
                        };
                        if (rank3_mod(mat, p) == target_rank) cnt++;
                    }
                }
            }
        }
    }
    return cnt;
}

/* 3. OEIS A357127 */
static uint64_t lpf(uint64_t n) {
    uint64_t g = 1;
    while ((n % 2) == 0) {
        g = 2;
        n /= 2;
    }
    for (uint64_t d = 3; d * d <= n; d += 2) {
        while ((n % d) == 0) {
            g = d;
            n /= d;
        }
    }
    if (n > 1) g = n;
    return g;
}

static uint64_t a357127(uint64_t n) {
    uint64_t p1 = lpf(n - 1);
    uint64_t p2 = lpf(n * n + n + 1);
    uint64_t p = p1 > p2 ? p1 : p2;
    return p > n ? p : 1;
}

/* 4. MO-217457 exact period-3 determinants */
static bool verify_mo217457(void) {
    Rat marg0 = rat_new(1, 4);
    Rat marg1 = rat_new(3, 4);
    Rat zero = rat_new(0, 1);
    Rat alpha[12], beta[12];
    alpha[0] = rat_new(1, 1);
    alpha[1] = zero;
    alpha[2] = rat_new(-16, 1);
    beta[0] = zero;
    beta[1] = rat_new(1, 1);
    beta[2] = rat_new(-7, 1);

    for (int n = 0; n < 9; ++n) {
        int idx = n + 3;
        Rat ma = (idx - 2 == 0) ? marg0 : ((idx - 2 == 1) ? marg1 : zero);
        Rat f_a = rat_sub(zero, ma);
        Rat conv = zero;
        for (int k = 0; k < idx; ++k) {
            Rat ak = (k == 0) ? marg0 : ((k == 1) ? marg1 : zero);
            int j = idx - 1 - k;
            Rat bj = (j == 0) ? marg0 : ((j == 1) ? marg1 : zero);
            conv = rat_add(conv, rat_mul(ak, bj));
        }
        Rat f_b = rat_add(rat_mul(f_a, marg0), rat_mul(marg0, conv));
        Rat sum_a = zero, sum_b = zero;
        for (int k = 0; k < n + 2; ++k) {
            Rat sk = (k + 1 == 3) ? marg1 : zero;
            sum_a = rat_add(sum_a, rat_mul(sk, alpha[n + 2 - k]));
            sum_b = rat_add(sum_b, rat_mul(sk, beta[n + 2 - k]));
        }
        alpha[idx] = rat_div(rat_sub(rat_add(alpha[n], f_a), sum_a), marg0);
        beta[idx] = rat_div(rat_sub(rat_add(beta[n], f_b), sum_b), marg0);
    }

    const int64_t exp_d1[6] = {1, 16, 10, 1, 16, 10};
    const int64_t exp_d2[4] = {-7, -1, -16, -10};
    for (int n = 0; n < 6; ++n) {
        Rat d1 = rat_sub(rat_mul(alpha[n], beta[n + 1]), rat_mul(beta[n], alpha[n + 1]));
        if (!rat_eq(d1, rat_new(exp_d1[n], 1))) return false;
    }
    for (int n = 0; n < 4; ++n) {
        Rat d2 = rat_sub(rat_mul(alpha[n], beta[n + 2]), rat_mul(beta[n], alpha[n + 2]));
        if (!rat_eq(d2, rat_new(exp_d2[n], 1))) return false;
    }
    return true;
}

/* 5. W_5 AME(6, 2) 20 balanced cuts & 693 Pauli expectations */
static bool verify_w5_ame6(int *cuts_out, int *paulis_out) {
    static const int edges[10][2] = {
        {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
        {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
    };
    int amp[64];
    for (int x = 0; x < 64; ++x) {
        int par = 0;
        for (int e = 0; e < 10; ++e) {
            par ^= ((x >> edges[e][0]) & 1) & ((x >> edges[e][1]) & 1);
        }
        amp[x] = par == 0 ? 1 : -1;
    }

    int cuts_ok = 0;
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            for (int c = b + 1; c < 6; ++c) {
                int s[3] = {a, b, c};
                int sc[3];
                int k = 0;
                for (int q = 0; q < 6; ++q) {
                    if (q != a && q != b && q != c) sc[k++] = q;
                }
                bool perfect = true;
                int scaled_purity = 0;
                for (int u = 0; u < 8; ++u) {
                    for (int w = 0; w < 8; ++w) {
                        int g = 0;
                        for (int v = 0; v < 8; ++v) {
                            int xu = 0, xw = 0;
                            for (int bit = 0; bit < 3; ++bit) {
                                if ((u >> bit) & 1) xu |= (1 << s[bit]);
                                if ((w >> bit) & 1) xw |= (1 << s[bit]);
                                if ((v >> bit) & 1) {
                                    xu |= (1 << sc[bit]);
                                    xw |= (1 << sc[bit]);
                                }
                            }
                            g += amp[xu] * amp[xw];
                        }
                        scaled_purity += g * g;
                        if (g != (u == w ? 8 : 0)) perfect = false;
                    }
                }
                if (perfect && scaled_purity == 512) cuts_ok++;
            }
        }
    }

    int paulis_ok = 0;
    int total = 0;
    for (int xm = 0; xm < 64; ++xm) {
        for (int zm = 0; zm < 64; ++zm) {
            int sup = xm | zm;
            int wt = __builtin_popcount((unsigned)sup);
            if (wt >= 1 && wt <= 3) {
                total++;
                int sum = 0;
                for (int x = 0; x < 64; ++x) {
                    int zp = __builtin_popcount((unsigned)(x & zm)) & 1;
                    sum += amp[x] * amp[x ^ xm] * (zp == 0 ? 1 : -1);
                }
                if (sum == 0) paulis_ok++;
            }
        }
    }
    *cuts_out = cuts_ok;
    *paulis_out = paulis_ok;
    return cuts_ok == 20 && total == 693 && paulis_ok == 693;
}

int main(void) {
    bool c4_ok = verify_c4_eigenvector();
    bool phase_ok = cycle_min_re(2) > 0.0 && cycle_min_re(3) > 0.0 &&
                    fabs(cycle_min_re(4)) < 1e-12;
    for (int n = 5; n <= 20; ++n) {
        if (cycle_min_re(n) >= 0.0) phase_ok = false;
    }

    bool mo298_ok = (count_sym2_mod(2, 1, 0) == 1 && count_sym2_mod(2, 1, 1) == 2 &&
                     count_sym3_mod(2, 3, 0) == 12 && count_sym3_mod(2, 3, 1) == 16 &&
                     count_sym3_mod(3, 1, 0) == 8 && count_sym3_mod(3, 1, 1) == 9 &&
                     count_sym2_mod(5, 2, 0) == 16 && count_sym2_mod(5, 2, 1) == 21);
    const uint64_t ps[6] = {3, 7, 11, 19, 23, 31};
    for (int i = 0; i < 6; ++i) {
        if (count_sym2_mod(ps[i], 1, 0) != 0 || count_sym2_mod(ps[i], 1, 1) != ps[i] + 1) {
            mo298_ok = false;
        }
    }

    uint64_t conj1_fail = 0;
    uint64_t conj2_ce = 0;
    uint64_t first_n = 0, first_m = 0, first_p = 0, first_g = 0;
    for (uint64_t n = 2; n <= 5000; ++n) {
        uint64_t p = a357127(n);
        if (p > 1) {
            uint64_t m = p - n - 1;
            if (m < 2 || a357127(m) != p) conj1_fail++;
            if (n < m) {
                uint64_t qn = n * n + n + 1;
                uint64_t qm = m * m + m + 1;
                uint64_t g = gcd_u64(qn, qm);
                if (g != p * gcd_u64(qn / p, m - n)) conj1_fail++;
                if (g != p) {
                    if (conj2_ce == 0) {
                        first_n = n;
                        first_m = m;
                        first_p = p;
                        first_g = g;
                    }
                    conj2_ce++;
                }
            }
        }
    }
    bool a357_ok = (conj1_fail == 0 && first_n == 35 && first_m == 61 &&
                    first_p == 97 && first_g == 1261);

    bool mo217_ok = verify_mo217457();

    int cuts = 0, paulis = 0;
    bool w5_ok = verify_w5_ame6(&cuts, &paulis);

    bool all_ok = c4_ok && phase_ok && mo298_ok && a357_ok && mo217_ok && w5_ok;

    printf("{\"engine\":\"iso-c11\",\"c4_ok\":%s,\"phase_ok\":%s,\"mo298064_ok\":%s,"
           "\"a357127_ok\":%s,\"a357127_conj2_ce\":%llu,\"mo217457_ok\":%s,"
           "\"w5_cuts\":%d,\"w5_paulis\":%d,\"all_passed\":%s}\n",
           c4_ok ? "true" : "false", phase_ok ? "true" : "false",
           mo298_ok ? "true" : "false", a357_ok ? "true" : "false",
           (unsigned long long)conj2_ce, mo217_ok ? "true" : "false", cuts, paulis,
           all_ok ? "true" : "false");
    return all_ok ? 0 : 1;
}
