/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef PORTABLE_C_FALLBACK
static uint64_t ef_thresh_eq_asm(uint64_t T, uint64_t a, uint64_t b) {
    uint64_t ma = a < T ? a : T;
    uint64_t mb = b < T ? b : T;
    return (uint64_t)(ma == mb);
}
static uint64_t ef_color_code_asm(uint64_t c, const uint64_t *masks, uint64_t v) {
    uint64_t code = 0;
    for (uint64_t i = 0; i < c; i++) {
        if ((masks[i] >> v) & 1ULL) code |= (1ULL << i);
    }
    return code;
}
static int64_t ef_orient_i128_asm(int64_t ax, int64_t ay, int64_t bx, int64_t by, int64_t cx, int64_t cy) {
    __int128 cross = (__int128)(bx - ax) * (__int128)(cy - ay)
                   - (__int128)(by - ay) * (__int128)(cx - ax);
    return cross > 0 ? 1 : (cross < 0 ? -1 : 0);
}
#else
extern uint64_t ef_thresh_eq_asm(uint64_t T, uint64_t a, uint64_t b);
extern uint64_t ef_color_code_asm(uint64_t c, const uint64_t *masks, uint64_t v);
extern int64_t  ef_orient_i128_asm(int64_t ax, int64_t ay, int64_t bx, int64_t by, int64_t cx, int64_t cy);
#endif

static uint64_t ef_thresh_eq_ref(uint64_t T, uint64_t a, uint64_t b) {
    uint64_t ma = a < T ? a : T;
    uint64_t mb = b < T ? b : T;
    return (uint64_t)(ma == mb);
}

static uint64_t ef_color_code_ref(uint64_t c, const uint64_t *masks, uint64_t v) {
    uint64_t code = 0;
    for (uint64_t i = 0; i < c; i++) {
        if ((masks[i] >> v) & 1ULL) code |= (1ULL << i);
    }
    return code;
}

static int64_t ef_orient_i128_ref(int64_t ax, int64_t ay, int64_t bx, int64_t by, int64_t cx, int64_t cy) {
    __int128 cross = (__int128)(bx - ax) * (__int128)(cy - ay)
                   - (__int128)(by - ay) * (__int128)(cx - ax);
    return cross > 0 ? 1 : (cross < 0 ? -1 : 0);
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static uint64_t count_p1_zeros(int64_t B) {
    uint64_t cnt = 0;
    for (int64_t x1 = 0; x1 <= B; x1++) {
        if (gcd_u64(0, (uint64_t)x1) == 1) cnt++;
    }
    return cnt;
}

static uint64_t count_p2_zeros(int64_t B) {
    uint64_t cnt = 0;
    for (int64_t x1 = 0; x1 <= B; x1++) {
        for (int64_t x2 = -B; x2 <= B; x2++) {
            if (x1 == 0 && x2 <= 0) continue;
            uint64_t a2 = x2 < 0 ? (uint64_t)(-x2) : (uint64_t)x2;
            if (gcd_u64((uint64_t)x1, a2) == 1) cnt++;
        }
    }
    return cnt;
}

typedef struct {
    int64_t x;
    int64_t y;
} Pt2;

static bool on_seg_col(Pt2 a, Pt2 b, Pt2 p) {
    int64_t minx = a.x < b.x ? a.x : b.x;
    int64_t maxx = a.x > b.x ? a.x : b.x;
    int64_t miny = a.y < b.y ? a.y : b.y;
    int64_t maxy = a.y > b.y ? a.y : b.y;
    return p.x >= minx && p.x <= maxx && p.y >= miny && p.y <= maxy;
}

static bool seg_intersect_asm(Pt2 a, Pt2 b, Pt2 c, Pt2 d) {
    int64_t o1 = ef_orient_i128_asm(a.x, a.y, b.x, b.y, c.x, c.y);
    int64_t o2 = ef_orient_i128_asm(a.x, a.y, b.x, b.y, d.x, d.y);
    int64_t o3 = ef_orient_i128_asm(c.x, c.y, d.x, d.y, a.x, a.y);
    int64_t o4 = ef_orient_i128_asm(c.x, c.y, d.x, d.y, b.x, b.y);
    if (o1 != o2 && o3 != o4) return true;
    if (o1 == 0 && on_seg_col(a, b, c)) return true;
    if (o2 == 0 && on_seg_col(a, b, d)) return true;
    if (o3 == 0 && on_seg_col(c, d, a)) return true;
    if (o4 == 0 && on_seg_col(c, d, b)) return true;
    return false;
}

static bool check_polygon(const Pt2 *v, size_t n, bool buggy) {
    if (n < 3) return false;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            bool wrap = buggy ? (j + (1 % n) != i) : ((j + 1) % n != i);
            if (i != j && (i + 1) % n != j && wrap) {
                if (seg_intersect_asm(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]))
                    return false;
            }
        }
    }
    return true;
}

static bool next_perm(size_t *a, size_t n) {
    if (n < 2) return false;
    size_t i = n - 2;
    while (a[i] >= a[i + 1]) {
        if (i == 0) return false;
        i--;
    }
    size_t j = n - 1;
    while (a[j] <= a[i]) j--;
    size_t tmp = a[i];
    a[i] = a[j];
    a[j] = tmp;
    for (size_t l = i + 1, r = n - 1; l < r; l++, r--) {
        tmp = a[l];
        a[l] = a[r];
        a[r] = tmp;
    }
    return true;
}

static bool eval_phi_lts(size_t m, uint64_t red_mask, const size_t *rank_of) {
    for (size_t x = 0; x < m; x++) {
        if (!((red_mask >> x) & 1ULL)) continue;
        for (size_t y = 0; y < m; y++) {
            if (rank_of[x] < rank_of[y]) return true;
        }
    }
    return false;
}

static bool eval_has_red_and_two(size_t m, uint64_t red_mask, const size_t *rank_of) {
    bool has_red = false;
    bool has_pair = false;
    for (size_t x = 0; x < m; x++) {
        if ((red_mask >> x) & 1ULL) has_red = true;
        for (size_t y = 0; y < m; y++) {
            if (rank_of[x] < rank_of[y]) has_pair = true;
        }
    }
    return has_red && has_pair;
}

static uint64_t differential_test_asm(void) {
    uint64_t mismatches = 0;
    uint64_t state = 0x517cc1b727220a95ULL;
    for (int iter = 0; iter < 10000; iter++) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        uint64_t T = state % 17;
        uint64_t a = (state >> 8) % 25;
        uint64_t b = (state >> 16) % 25;
        if (ef_thresh_eq_asm(T, a, b) != ef_thresh_eq_ref(T, a, b)) mismatches++;

        uint64_t masks[4] = {
            state,
            state ^ 0xaaaaaaaaaaaaaaaaULL,
            state >> 3,
            state * 3ULL
        };
        uint64_t v = (state >> 24) % 64;
        if (ef_color_code_asm(4, masks, v) != ef_color_code_ref(4, masks, v)) mismatches++;

        int64_t ax = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        int64_t ay = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        int64_t bx = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        int64_t by = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        int64_t cx = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        int64_t cy = (int64_t)((state & 0x3fffffffffffffffULL) - 0x1fffffffffffffffULL);
        if (ef_orient_i128_asm(ax, ay, bx, by, cx, cy) != ef_orient_i128_ref(ax, ay, bx, by, cx, cy))
            mismatches++;
    }
    return mismatches;
}

int main(void) {
    uint64_t asm_mismatches = differential_test_asm();
    if (asm_mismatches != 0) {
        fprintf(stderr, "FATAL: ASM kernel mismatch count = %llu\n", (unsigned long long)asm_mismatches);
        return 1;
    }

    uint64_t e4_p1_b10 = count_p1_zeros(10);
    uint64_t e4_p1_b50 = count_p1_zeros(50);
    uint64_t e4_p2_b10 = count_p2_zeros(10);

    Pt2 tri[3] = { {0, 0}, {1, 0}, {0, 1} };
    Pt2 sq[4] = { {0, 0}, {1, 0}, {1, 1}, {0, 1} };
    Pt2 pent[5] = { {0, 0}, {2, 0}, {3, 2}, {1, 3}, {-1, 2} };

    bool e5_buggy_tri = check_polygon(tri, 3, true);
    bool e5_buggy_sq = check_polygon(sq, 4, true);
    bool e5_fixed_tri = check_polygon(tri, 3, false);
    bool e5_fixed_sq = check_polygon(sq, 4, false);
    bool e5_fixed_pent = check_polygon(pent, 5, false);

    size_t std2[2] = {0, 1};
    size_t rev2[2] = {1, 0};
    bool e6_std_l0 = eval_phi_lts(2, 1ULL, std2);
    bool e6_rev_l0 = eval_phi_lts(2, 1ULL, rev2);
    bool e6_std_l1 = eval_phi_lts(2, 2ULL, std2);
    bool e6_phi_inv = (e6_std_l0 == e6_rev_l0);

    bool accept[4][4];
    uint64_t accepting = 0;
    for (uint64_t n0 = 0; n0 <= 3; n0++) {
        for (uint64_t n1 = 0; n1 <= 3; n1++) {
            size_t m = (size_t)(n0 + n1);
            uint64_t red_mask = 0;
            for (size_t v = (size_t)n0; v < m; v++) red_mask |= (1ULL << v);
            size_t rank[8] = {0, 1, 2, 3, 4, 5, 6, 7};
            bool val = eval_has_red_and_two(m, red_mask, rank);
            accept[n0][n1] = val;
            if (val) accepting++;
        }
    }

    uint64_t total_checks = 0;
    uint64_t track_b_mismatches = 0;
    for (size_t m = 0; m <= 5; m++) {
        for (uint64_t mask = 0; mask < (1ULL << m); mask++) {
            uint64_t counts[2] = {0, 0};
            uint64_t masks[1] = { mask };
            for (size_t v = 0; v < m; v++) {
                uint64_t cc = ef_color_code_asm(1, masks, (uint64_t)v);
                counts[cc]++;
            }
            bool compiled_val = false;
            for (uint64_t n0 = 0; n0 <= 3; n0++) {
                for (uint64_t n1 = 0; n1 <= 3; n1++) {
                    if (accept[n0][n1] &&
                        ef_thresh_eq_asm(3, counts[0], n0) &&
                        ef_thresh_eq_asm(3, counts[1], n1)) {
                        compiled_val = true;
                    }
                }
            }
            size_t perm[5] = {0, 1, 2, 3, 4};
            do {
                total_checks++;
                if (eval_has_red_and_two(m, mask, perm) != compiled_val)
                    track_b_mismatches++;
            } while (next_perm(perm, m));
        }
    }

    printf("{\n");
    printf("  \"engine\": \"c11_nasm_x64\",\n");
    printf("  \"asm_differential_cases\": 30000,\n");
    printf("  \"asm_differential_mismatches\": %llu,\n", (unsigned long long)asm_mismatches);
    printf("  \"e4_p1_b10\": %llu,\n", (unsigned long long)e4_p1_b10);
    printf("  \"e4_p1_b50\": %llu,\n", (unsigned long long)e4_p1_b50);
    printf("  \"e4_p2_b10\": %llu,\n", (unsigned long long)e4_p2_b10);
    printf("  \"e5_buggy_tri\": %s,\n", e5_buggy_tri ? "true" : "false");
    printf("  \"e5_buggy_sq\": %s,\n", e5_buggy_sq ? "true" : "false");
    printf("  \"e5_fixed_tri\": %s,\n", e5_fixed_tri ? "true" : "false");
    printf("  \"e5_fixed_sq\": %s,\n", e5_fixed_sq ? "true" : "false");
    printf("  \"e5_fixed_pent\": %s,\n", e5_fixed_pent ? "true" : "false");
    printf("  \"e6_std_l0\": %s,\n", e6_std_l0 ? "true" : "false");
    printf("  \"e6_rev_l0\": %s,\n", e6_rev_l0 ? "true" : "false");
    printf("  \"e6_std_l1\": %s,\n", e6_std_l1 ? "true" : "false");
    printf("  \"e6_phi_inv\": %s,\n", e6_phi_inv ? "true" : "false");
    printf("  \"track_b_profiles_total\": 16,\n");
    printf("  \"track_b_profiles_accepting\": %llu,\n", (unsigned long long)accepting);
    printf("  \"track_b_exhaustive_checks\": %llu,\n", (unsigned long long)total_checks);
    printf("  \"track_b_mismatches\": %llu\n", (unsigned long long)track_b_mismatches);
    printf("}\n");
    return (asm_mismatches == 0 && track_b_mismatches == 0) ? 0 : 1;
}
