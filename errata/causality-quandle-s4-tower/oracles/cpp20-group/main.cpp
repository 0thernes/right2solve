// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent C++20 Small-Group Derived Series [G'', G] & Minimality Census Oracle.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

struct GroupTable {
    std::string name;
    int n;
    std::vector<int> mul; // n * n
    std::vector<int> inv; // n
    int id = 0;

    int op(int a, int b) const { return mul[a * n + b]; }
    int comm(int a, int b) const { return op(op(op(inv[a], inv[b]), a), b); }
    int qconj(int x, int y) const { return op(op(inv[y], x), y); }
    int qconji(int x, int y) const { return op(op(y, x), inv[y]); }
};

static std::set<int> subgroup_closure(const GroupTable& G, std::set<int> gens) {
    gens.insert(G.id);
    bool changed = true;
    while (changed) {
        changed = false;
        std::vector<int> cur(gens.begin(), gens.end());
        for (int a : cur) {
            if (gens.insert(G.inv[a]).second) changed = true;
            for (int b : cur) {
                if (gens.insert(G.op(a, b)).second) changed = true;
            }
        }
    }
    return gens;
}

static std::set<int> derived(const GroupTable& G, const std::set<int>& H) {
    std::set<int> gens;
    for (int a : H) for (int b : H) gens.insert(G.comm(a, b));
    return subgroup_closure(G, gens);
}

static bool is_central(const GroupTable& G, const std::set<int>& H) {
    for (int z : H) {
        for (int g = 0; g < G.n; ++g) {
            if (G.op(z, g) != G.op(g, z)) return false;
        }
    }
    return true;
}

static GroupTable make_dihedral(int m) {
    int n = 2 * m;
    GroupTable G{"D_" + std::to_string(m), n, std::vector<int>(n * n), std::vector<int>(n), 0};
    for (int i = 0; i < n; ++i) {
        int r1 = i % m, f1 = i / m;
        for (int j = 0; j < n; ++j) {
            int r2 = j % m, f2 = j / m;
            int r = f1 ? ((r1 + m - r2) % m) : ((r1 + r2) % m);
            int f = f1 ^ f2;
            G.mul[i * n + j] = f * m + r;
        }
        G.inv[i] = f1 ? i : ((m - r1) % m);
    }
    return G;
}

static GroupTable make_q8() {
    // 0:+1, 1:-1, 2:+i, 3:-i, 4:+j, 5:-j, 6:+k, 7:-k
    static const int T[8][8] = {
        {0,1,2,3,4,5,6,7},{1,0,3,2,5,4,7,6},
        {2,3,1,0,6,7,5,4},{3,2,0,1,7,6,4,5},
        {4,5,7,6,1,0,2,3},{5,4,6,7,0,1,3,2},
        {6,7,4,5,3,2,1,0},{7,6,5,4,2,3,0,1}
    };
    GroupTable G{"Q_8", 8, std::vector<int>(64), {0,1,3,2,5,4,7,6}, 0};
    for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) G.mul[i * 8 + j] = T[i][j];
    return G;
}

static GroupTable make_aff_f5() {
    // Aff(F_5) = { (a, b) : a in {1,2,3,4}, b in {0..4} }, order 20, metabelian!
    std::vector<std::pair<int,int>> e;
    for (int a = 1; a <= 4; ++a) for (int b = 0; b < 5; ++b) e.push_back({a, b});
    int n = 20;
    GroupTable G{"Aff(F_5)", n, std::vector<int>(n * n), std::vector<int>(n), 0};
    auto find = [&](int a, int b) {
        for (int i = 0; i < n; ++i) if (e[i].first == a && e[i].second == b) return i;
        return -1;
    };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int a = (e[i].first * e[j].first) % 5;
            int b = (e[i].first * e[j].second + e[i].second) % 5;
            G.mul[i * n + j] = find(a, b);
        }
        int ai = 1; while ((e[i].first * ai) % 5 != 1) ++ai;
        int bi = (5 - (ai * e[i].second) % 5) % 5;
        G.inv[i] = find(ai, bi);
    }
    return G;
}

static GroupTable make_f21() {
    // Non-abelian Frobenius group F_21 = Z_7 x| Z_3 (order 21, smallest odd non-abelian group, metabelian!)
    std::vector<std::pair<int,int>> e;
    int pow2[3] = {1, 2, 4};
    for (int c = 0; c < 3; ++c) for (int b = 0; b < 7; ++b) e.push_back({c, b});
    int n = 21;
    GroupTable G{"F_21", n, std::vector<int>(n * n), std::vector<int>(n), 0};
    auto find = [&](int c, int b) { return c * 7 + b; };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int c = (e[i].first + e[j].first) % 3;
            int b = (e[i].second + pow2[e[i].first] * e[j].second) % 7;
            G.mul[i * n + j] = find(c, b);
        }
        int ci = (3 - e[i].first) % 3;
        int bi = (7 - (pow2[ci] * e[i].second) % 7) % 7;
        G.inv[i] = find(ci, bi);
    }
    return G;
}

static GroupTable make_s4(bool only_a4) {
    std::vector<std::array<int,4>> perms;
    std::array<int,4> p = {0,1,2,3};
    do {
        int invs = 0;
        for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) if (p[i] > p[j]) ++invs;
        if (!only_a4 || (invs % 2 == 0)) perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    int n = (int)perms.size();
    GroupTable G{only_a4 ? "A_4" : "S_4", n, std::vector<int>(n * n), std::vector<int>(n), 0};
    auto find = [&](const std::array<int,4>& q) {
        return (int)(std::find(perms.begin(), perms.end(), q) - perms.begin());
    };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            std::array<int,4> r;
            for (int k = 0; k < 4; ++k) r[k] = perms[i][perms[j][k]];
            G.mul[i * n + j] = find(r);
        }
        std::array<int,4> iv;
        for (int k = 0; k < 4; ++k) iv[perms[i][k]] = k;
        G.inv[i] = find(iv);
    }
    return G;
}

static GroupTable make_sl23() {
    std::vector<std::array<int,4>> ms;
    for (int a=0;a<3;++a) for (int b=0;b<3;++b) for (int c=0;c<3;++c) for (int d=0;d<3;++d)
        if ((a*d + 3 - (b*c)%3)%3 == 1) ms.push_back({a,b,c,d});
    int n = (int)ms.size();
    GroupTable G{"SL(2,3)", n, std::vector<int>(n * n), std::vector<int>(n), 0};
    auto find = [&](const std::array<int,4>& q) {
        return (int)(std::find(ms.begin(), ms.end(), q) - ms.begin());
    };
    G.id = find({1,0,0,1});
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            auto& x = ms[i]; auto& y = ms[j];
            G.mul[i * n + j] = find({(x[0]*y[0]+x[1]*y[2])%3, (x[0]*y[1]+x[1]*y[3])%3,
                                     (x[2]*y[0]+x[3]*y[2])%3, (x[2]*y[1]+x[3]*y[3])%3});
        }
        auto& x = ms[i];
        G.inv[i] = find({x[3], (3-x[1])%3, (3-x[2])%3, x[0]});
    }
    return G;
}

static GroupTable make_a5() {
    std::vector<std::array<int,5>> perms;
    std::array<int,5> p = {0,1,2,3,4};
    do {
        int invs = 0;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) if (p[i] > p[j]) ++invs;
        if (invs % 2 == 0) perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    int n = (int)perms.size();
    GroupTable G{"A_5", n, std::vector<int>(n * n), std::vector<int>(n), 0};
    auto find = [&](const std::array<int,5>& q) {
        return (int)(std::find(perms.begin(), perms.end(), q) - perms.begin());
    };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            std::array<int,5> r;
            for (int k = 0; k < 5; ++k) r[k] = perms[i][perms[j][k]];
            G.mul[i * n + j] = find(r);
        }
        std::array<int,5> iv;
        for (int k = 0; k < 5; ++k) iv[perms[i][k]] = k;
        G.inv[i] = find(iv);
    }
    return G;
}

int main() {
    std::vector<GroupTable> groups = {
        make_dihedral(3), make_dihedral(4), make_q8(), make_dihedral(5),
        make_dihedral(6), make_s4(true), make_dihedral(7), make_dihedral(8),
        make_aff_f5(), make_f21(), make_dihedral(12), make_sl23(), make_s4(false), make_a5()
    };

    std::cout << "{\n  \"engine\": \"cpp20-derived-series-census\",\n  \"groups\": [\n";
    for (size_t gi = 0; gi < groups.size(); ++gi) {
        const auto& G = groups[gi];
        std::set<int> all;
        for (int i = 0; i < G.n; ++i) all.insert(i);
        auto d1 = derived(G, all);
        auto d2 = derived(G, d1);
        bool metabelian = (d2.size() == 1);
        bool central_by_metabelian = is_central(G, d2);

        // Compute H#H count and check if any wing has multiplicity > 1
        uint64_t hh = 0;
        for (int x3 = 0; x3 < G.n; ++x3) {
            uint64_t deg = 0;
            for (int x1 = 0; x1 < G.n; ++x1) if (G.op(x1, x3) == G.op(x3, x1)) ++deg;
            hh += deg * deg;
        }
        bool has_branch = false;
        for (int t : d1) {
            int sols = 0;
            for (int a = 0; a < G.n; ++a) {
                int rhs = G.op(G.op(G.op(G.op(G.inv[t], G.inv[a]), t), a), t);
                if (a == rhs) ++sols;
            }
            if (sols > 1) {
                // Check if solutions produce distinct (p,q) for at least one (u,v) with v^-1 u = t
                for (int v = 0; v < G.n && !has_branch; ++v) {
                    int u = G.op(v, t);
                    std::set<std::pair<int,int>> pqs;
                    for (int a = 0; a < G.n; ++a) {
                        int rhs = G.op(G.op(G.op(G.op(G.inv[t], G.inv[a]), t), a), t);
                        if (a == rhs) {
                            int k = G.op(a, G.inv[v]);
                            pqs.insert({G.qconj(u, k), G.qconj(v, k)});
                        }
                    }
                    if (pqs.size() > 1) has_branch = true;
                }
            }
        }
        // Assert Theorem 3 consistency: central_by_metabelian => !has_branch!
        if (central_by_metabelian && has_branch) return 99;
        std::cout << "    {\"name\": \"" << G.name << "\", \"order\": " << G.n
                  << ", \"derived_size\": " << d1.size()
                  << ", \"second_derived_size\": " << d2.size()
                  << ", \"metabelian\": " << (metabelian ? "true" : "false")
                  << ", \"central_by_metabelian\": " << (central_by_metabelian ? "true" : "false")
                  << ", \"hh_count\": " << hh
                  << ", \"clasp_branches\": " << (has_branch ? "true" : "false") << "}"
                  << (gi + 1 < groups.size() ? ",\n" : "\n");
    }
    std::cout << "  ]\n}\n";
    return 0;
}
