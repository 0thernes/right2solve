// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent C++20 Exhaustive Ehrenfeucht-Fraisse Back-and-Forth Game Solver & Oracle

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace {

constexpr int64_t gcd_i64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

constexpr int count_p1_zeros(int B) {
    int c = 0;
    for (int x1 = 0; x1 <= B; ++x1) {
        if (gcd_i64(0, x1) == 1) ++c;
    }
    return c;
}
static_assert(count_p1_zeros(10) == 1, "E4 P1 count must be 1");
static_assert(count_p1_zeros(50) == 1, "E4 P1 count must be 1");

int count_p2_zeros(int B) {
    int c = 0;
    for (int x1 = 0; x1 <= B; ++x1) {
        for (int x2 = -B; x2 <= B; ++x2) {
            if (x1 == 0 && x2 <= 0) continue;
            if (gcd_i64(x1, x2) == 1) ++c;
        }
    }
    return c;
}

struct Pt2 {
    int64_t x;
    int64_t y;
};

constexpr int orient128(Pt2 a, Pt2 b, Pt2 c) {
    __int128 cr = (__int128)(b.x - a.x) * (__int128)(c.y - a.y)
                - (__int128)(b.y - a.y) * (__int128)(c.x - a.x);
    return cr > 0 ? 1 : (cr < 0 ? -1 : 0);
}

constexpr bool on_seg(Pt2 a, Pt2 b, Pt2 p) {
    return p.x >= std::min(a.x, b.x) && p.x <= std::max(a.x, b.x) &&
           p.y >= std::min(a.y, b.y) && p.y <= std::max(a.y, b.y);
}

constexpr bool seg_inter(Pt2 a, Pt2 b, Pt2 c, Pt2 d) {
    int o1 = orient128(a, b, c), o2 = orient128(a, b, d);
    int o3 = orient128(c, d, a), o4 = orient128(c, d, b);
    if (o1 != o2 && o3 != o4) return true;
    if (o1 == 0 && on_seg(a, b, c)) return true;
    if (o2 == 0 && on_seg(a, b, d)) return true;
    if (o3 == 0 && on_seg(c, d, a)) return true;
    if (o4 == 0 && on_seg(c, d, b)) return true;
    return false;
}

bool check_polygon(const std::vector<Pt2>& v, bool buggy) {
    const size_t n = v.size();
    if (n < 3) return false;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            bool wrap = buggy ? (j + (1 % n) != i) : ((j + 1) % n != i);
            if (i != j && (i + 1) % n != j && wrap) {
                if (seg_inter(v[i], v[(i + 1) % n], v[j], v[(j + 1) % n]))
                    return false;
            }
        }
    }
    return true;
}

bool partial_iso_ok(const std::vector<int>& colA, const std::vector<int>& colB,
                    const std::vector<int>& pA, const std::vector<int>& pB,
                    int a, int b) {
    if (colA[a] != colB[b]) return false;
    for (size_t i = 0; i < pA.size(); ++i) {
        if ((pA[i] == a) != (pB[i] == b)) return false;
        if ((pA[i] < a) != (pB[i] < b)) return false;
    }
    return true;
}

bool duplicator_wins_ef(int rounds_left,
                        const std::vector<int>& colA, const std::vector<int>& colB,
                        std::vector<int>& pA, std::vector<int>& pB) {
    if (rounds_left == 0) return true;
    for (int a = 0; a < (int)colA.size(); ++a) {
        bool dup_found = false;
        for (int b = 0; b < (int)colB.size(); ++b) {
            if (partial_iso_ok(colA, colB, pA, pB, a, b)) {
                pA.push_back(a); pB.push_back(b);
                if (duplicator_wins_ef(rounds_left - 1, colA, colB, pA, pB))
                    dup_found = true;
                pA.pop_back(); pB.pop_back();
                if (dup_found) break;
            }
        }
        if (!dup_found) return false;
    }
    for (int b = 0; b < (int)colB.size(); ++b) {
        bool dup_found = false;
        for (int a = 0; a < (int)colA.size(); ++a) {
            if (partial_iso_ok(colA, colB, pA, pB, a, b)) {
                pA.push_back(a); pB.push_back(b);
                if (duplicator_wins_ef(rounds_left - 1, colA, colB, pA, pB))
                    dup_found = true;
                pA.pop_back(); pB.pop_back();
                if (dup_found) break;
            }
        }
        if (!dup_found) return false;
    }
    return true;
}

std::vector<int> block_colors(int n0, int n1) {
    std::vector<int> v;
    v.insert(v.end(), n0, 0);
    v.insert(v.end(), n1, 1);
    return v;
}

} // namespace

int main() {
    int ef_game_pairs_verified = 0;
    int ef_game_failures = 0;
    for (int a0 = 0; a0 <= 4; ++a0) {
        for (int a1 = 0; a1 <= 4; ++a1) {
            for (int b0 = 0; b0 <= 4; ++b0) {
                for (int b1 = 0; b1 <= 4; ++b1) {
                    bool same_t3 = (std::min(a0, 3) == std::min(b0, 3)) &&
                                   (std::min(a1, 3) == std::min(b1, 3));
                    std::vector<int> pA, pB;
                    bool dup = duplicator_wins_ef(2, block_colors(a0, a1), block_colors(b0, b1), pA, pB);
                    ef_game_pairs_verified++;
                    if (same_t3 != dup) ef_game_failures++;
                }
            }
        }
    }
    std::vector<int> pA, pB;
    bool ef3_6_vs_7 = duplicator_wins_ef(3, block_colors(6, 0), block_colors(7, 0), pA, pB);
    bool ef3_7_vs_8 = duplicator_wins_ef(3, block_colors(7, 0), block_colors(8, 0), pA, pB);

    const int e4_p1_b10 = count_p1_zeros(10);
    const int e4_p1_b50 = count_p1_zeros(50);
    const int e4_p2_b10 = count_p2_zeros(10);

    const std::vector<Pt2> tri = {{0,0},{1,0},{0,1}};
    const std::vector<Pt2> sq  = {{0,0},{1,0},{1,1},{0,1}};
    const std::vector<Pt2> pent = {{0,0},{2,0},{3,2},{1,3},{-1,2}};
    const bool e5_buggy_tri = check_polygon(tri, true);
    const bool e5_buggy_sq  = check_polygon(sq, true);
    const bool e5_fixed_tri = check_polygon(tri, false);
    const bool e5_fixed_sq  = check_polygon(sq, false);
    const bool e5_fixed_pent = check_polygon(pent, false);

    auto eval_phi = [](size_t m, uint64_t mask, const std::vector<size_t>& r) {
        for (size_t x = 0; x < m; ++x)
            if ((mask >> x) & 1ULL)
                for (size_t y = 0; y < m; ++y)
                    if (r[x] < r[y]) return true;
        return false;
    };
    auto eval_red2 = [](size_t m, uint64_t mask, const std::vector<size_t>& r) {
        bool red = false, pair = false;
        for (size_t x = 0; x < m; ++x) {
            if ((mask >> x) & 1ULL) red = true;
            for (size_t y = 0; y < m; ++y) if (r[x] < r[y]) pair = true;
        }
        return red && pair;
    };

    const bool e6_std_l0 = eval_phi(2, 1ULL, {0, 1});
    const bool e6_rev_l0 = eval_phi(2, 1ULL, {1, 0});
    const bool e6_std_l1 = eval_phi(2, 2ULL, {0, 1});
    const bool e6_phi_inv = (e6_std_l0 == e6_rev_l0);

    int accepting = 0;
    bool acc[4][4]{};
    for (int n0 = 0; n0 <= 3; ++n0) {
        for (int n1 = 0; n1 <= 3; ++n1) {
            size_t m = (size_t)(n0 + n1);
            uint64_t mask = 0;
            for (size_t v = (size_t)n0; v < m; ++v) mask |= (1ULL << v);
            std::vector<size_t> r(m);
            std::iota(r.begin(), r.end(), 0);
            acc[n0][n1] = eval_red2(m, mask, r);
            if (acc[n0][n1]) ++accepting;
        }
    }

    size_t total_checks = 0, mismatches = 0;
    for (size_t m = 0; m <= 5; ++m) {
        for (uint64_t mask = 0; mask < (1ULL << m); ++mask) {
            int n0 = 0, n1 = 0;
            for (size_t v = 0; v < m; ++v) ((mask >> v) & 1ULL) ? ++n1 : ++n0;
            bool compiled = acc[std::min(n0, 3)][std::min(n1, 3)];
            std::vector<size_t> p(m);
            std::iota(p.begin(), p.end(), 0);
            do {
                ++total_checks;
                if (eval_red2(m, mask, p) != compiled) ++mismatches;
            } while (std::next_permutation(p.begin(), p.end()));
        }
    }

    auto bstr = [](bool b) { return b ? "true" : "false"; };
    std::cout << "{\n"
              << "  \"engine\": \"cpp20_ef_solver\",\n"
              << "  \"ef_q2_pairs_verified\": " << ef_game_pairs_verified << ",\n"
              << "  \"ef_q2_theorem_mismatches\": " << ef_game_failures << ",\n"
              << "  \"ef_q3_sharp_6_vs_7_dup_wins\": " << bstr(ef3_6_vs_7) << ",\n"
              << "  \"ef_q3_sharp_7_vs_8_dup_wins\": " << bstr(ef3_7_vs_8) << ",\n"
              << "  \"e4_p1_b10\": " << e4_p1_b10 << ",\n"
              << "  \"e4_p1_b50\": " << e4_p1_b50 << ",\n"
              << "  \"e4_p2_b10\": " << e4_p2_b10 << ",\n"
              << "  \"e5_buggy_tri\": " << bstr(e5_buggy_tri) << ",\n"
              << "  \"e5_buggy_sq\": " << bstr(e5_buggy_sq) << ",\n"
              << "  \"e5_fixed_tri\": " << bstr(e5_fixed_tri) << ",\n"
              << "  \"e5_fixed_sq\": " << bstr(e5_fixed_sq) << ",\n"
              << "  \"e5_fixed_pent\": " << bstr(e5_fixed_pent) << ",\n"
              << "  \"e6_std_l0\": " << bstr(e6_std_l0) << ",\n"
              << "  \"e6_rev_l0\": " << bstr(e6_rev_l0) << ",\n"
              << "  \"e6_std_l1\": " << bstr(e6_std_l1) << ",\n"
              << "  \"e6_phi_inv\": " << bstr(e6_phi_inv) << ",\n"
              << "  \"track_b_profiles_total\": 16,\n"
              << "  \"track_b_profiles_accepting\": " << accepting << ",\n"
              << "  \"track_b_exhaustive_checks\": " << total_checks << ",\n"
              << "  \"track_b_mismatches\": " << mismatches << "\n"
              << "}\n";
    return (ef_game_failures == 0 && !ef3_6_vs_7 && ef3_7_vs_8 && mismatches == 0) ? 0 : 1;
}
