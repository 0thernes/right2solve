/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * ISO C11 verification engine linked against hand-written x86-64 GAS assembly
 * kernels (`asm/errata_kernels.S`). Compiled strictly with:
 *   -O3 -std=c11 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern uint64_t gcd_u64_asm(uint64_t a, uint64_t b);
extern int64_t orient2d_i64_asm(int64_t px, int64_t py,
                                int64_t qx, int64_t qy,
                                int64_t rx, int64_t ry);

static uint64_t gcd_u64_c(uint64_t a, uint64_t b) {
    while (b != 0U) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t orient2d_i64_c(int64_t px, int64_t py,
                              int64_t qx, int64_t qy,
                              int64_t rx, int64_t ry) {
    return (qx - px) * (ry - py) - (qy - py) * (rx - px);
}

static bool on_seg_box(int64_t ax, int64_t ay, int64_t bx, int64_t by,
                       int64_t rx, int64_t ry) {
    int64_t minx = ax < bx ? ax : bx;
    int64_t maxx = ax > bx ? ax : bx;
    int64_t miny = ay < by ? ay : by;
    int64_t maxy = ay > by ? ay : by;
    return minx <= rx && rx <= maxx && miny <= ry && ry <= maxy;
}

static bool seg_intersect_asm(int64_t ax, int64_t ay, int64_t bx, int64_t by,
                              int64_t cx, int64_t cy, int64_t dx, int64_t dy) {
    int64_t o1 = orient2d_i64_asm(ax, ay, bx, by, cx, cy);
    int64_t o2 = orient2d_i64_asm(ax, ay, bx, by, dx, dy);
    int64_t o3 = orient2d_i64_asm(cx, cy, dx, dy, ax, ay);
    int64_t o4 = orient2d_i64_asm(cx, cy, dx, dy, bx, by);
    bool s1 = (o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0);
    bool s2 = (o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0);
    return (s1 && s2) ||
           (o1 == 0 && on_seg_box(ax, ay, bx, by, cx, cy)) ||
           (o2 == 0 && on_seg_box(ax, ay, bx, by, dx, dy)) ||
           (o3 == 0 && on_seg_box(cx, cy, dx, dy, ax, ay)) ||
           (o4 == 0 && on_seg_box(cx, cy, dx, dy, bx, by));
}

int main(void) {
    /* 1. Cross-check 100,000 deterministic x86-64 ASM vs ISO C11 kernel evaluations */
    uint64_t state = 0x9e3779b97f4a7c15ULL;
    uint64_t asm_parity_trials = 100000ULL;
    bool asm_gcd_parity = true;
    bool asm_orient_parity = true;

    for (uint64_t t = 0; t < asm_parity_trials; ++t) {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        uint64_t r1 = state * 0x2545F4914F6CDD1DULL;
        uint64_t a = (r1 & 0xFFFFFU) + 1ULL;
        uint64_t b = ((r1 >> 20) & 0xFFFFFU) + 1ULL;
        if (gcd_u64_asm(a, b) != gcd_u64_c(a, b)) {
            asm_gcd_parity = false;
        }
        int64_t px = (int64_t)((r1 & 0x3FFULL)) - 512;
        int64_t py = (int64_t)(((r1 >> 10) & 0x3FFULL)) - 512;
        int64_t qx = (int64_t)(((r1 >> 20) & 0x3FFULL)) - 512;
        int64_t qy = (int64_t)(((r1 >> 30) & 0x3FFULL)) - 512;
        int64_t rx = (int64_t)(((r1 >> 40) & 0x3FFULL)) - 512;
        int64_t ry = (int64_t)(((r1 >> 50) & 0x3FFULL)) - 512;
        if (orient2d_i64_asm(px, py, qx, qy, rx, ry) !=
            orient2d_i64_c(px, py, qx, qy, rx, ry)) {
            asm_orient_parity = false;
        }
    }

    /* 2. Exact Manin coprimeGrid & Dirichlet partition via x86-64 ASM gcd up to M = 250 */
    enum { M_MAX = 250 };
    uint64_t cgrid[M_MAX + 1];
    uint64_t tsum[M_MAX + 1];
    cgrid[0] = 0;
    tsum[0] = 0;
    for (uint64_t m = 1; m <= M_MAX; ++m) {
        uint64_t phi_m = 0;
        for (uint64_t j = 0; j < m; ++j) {
            if (gcd_u64_asm(j, m) == 1ULL) {
                phi_m++;
            }
        }
        tsum[m] = tsum[m - 1] + phi_m;
        cgrid[m] = 2ULL * tsum[m] - 1ULL;
    }

    /* Direct brute-force double loop on M = 100 using x86-64 ASM gcd */
    uint64_t direct_cg_100 = 0;
    for (uint64_t a = 1; a <= 100; ++a) {
        for (uint64_t b = 1; b <= 100; ++b) {
            if (gcd_u64_asm(a, b) == 1ULL) {
                direct_cg_100++;
            }
        }
    }
    bool direct_matches_formula = (direct_cg_100 == cgrid[100]);

    bool dirichlet_ok = true;
    for (uint64_t m = 1; m <= M_MAX; ++m) {
        uint64_t s = 0;
        for (uint64_t d = 1; d <= m; ++d) {
            s += cgrid[m / d];
        }
        if (s != m * m) {
            dirichlet_ok = false;
        }
    }

    /* 3. Exact Holyhedron punctured-square witness via x86-64 ASM orient2d */
    const int64_t outer[4][2] = {{0, 0}, {4, 0}, {4, 4}, {0, 4}};
    const int64_t hole[4][2]  = {{1, 1}, {3, 1}, {3, 3}, {1, 3}};
    int64_t area_out = 0;
    int64_t area_hole = 0;
    for (size_t i = 0; i < 4; ++i) {
        size_t nxt = (i + 1U) % 4U;
        area_out += outer[i][0] * outer[nxt][1] - outer[nxt][0] * outer[i][1];
        area_hole += hole[i][0] * hole[nxt][1] - hole[nxt][0] * hole[i][1];
    }
    bool holy_ok = (area_out == 32 && area_hole == 8);
    for (size_t i = 0; i < 4; ++i) {
        size_t inxt = (i + 1U) % 4U;
        for (size_t j = 0; j < 4; ++j) {
            size_t jnxt = (j + 1U) % 4U;
            if (seg_intersect_asm(outer[i][0], outer[i][1], outer[inxt][0], outer[inxt][1],
                                  hole[j][0], hole[j][1], hole[jnxt][0], hole[jnxt][1])) {
                holy_ok = false;
            }
            if (orient2d_i64_asm(outer[i][0], outer[i][1], outer[inxt][0], outer[inxt][1],
                                 hole[j][0], hole[j][1]) <= 0) {
                holy_ok = false;
            }
        }
    }

    printf("{\n");
    printf("  \"engine\": \"iso-c11-plus-x86_64-gas-asm\",\n");
    printf("  \"asm_parity_trials\": %" PRIu64 ",\n", asm_parity_trials);
    printf("  \"asm_gcd_parity\": %s,\n", asm_gcd_parity ? "true" : "false");
    printf("  \"asm_orient2d_parity\": %s,\n", asm_orient_parity ? "true" : "false");
    printf("  \"manin_M100_direct_coprime_grid\": %" PRIu64 ",\n", direct_cg_100);
    printf("  \"manin_M100_p1_count\": %" PRIu64 ",\n", 4ULL * tsum[100]);
    printf("  \"manin_M250_p1_count\": %" PRIu64 ",\n", 4ULL * tsum[250]);
    printf("  \"manin_direct_matches_totient_formula\": %s,\n", direct_matches_formula ? "true" : "false");
    printf("  \"manin_dirichlet_exact_up_to_250\": %s,\n", dirichlet_ok ? "true" : "false");
    printf("  \"holyhedron_net_area2\": %" PRId64 ",\n", area_out - area_hole);
    printf("  \"holyhedron_punctured_square_asm_valid\": %s\n", holy_ok ? "true" : "false");
    printf("}\n");
    return (asm_gcd_parity && asm_orient_parity && direct_matches_formula && dirichlet_ok && holy_ok) ? 0 : 1;
}
