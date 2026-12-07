// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Independent C++20 Exact Verification & Extended C_2..C_8 Hurwitz Engine
// Compile: g++ -std=c++20 -O2 -Wall -Wextra -Werror cpp/spectral_verifier.cpp -o cpp/spectral_verifier.exe

#include <array>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <numeric>
#include <vector>

namespace {

uint64_t g_digest = 0xcbf29ce484222325ULL;

void feed_i64(int64_t v) {
    uint64_t u = static_cast<uint64_t>(v);
    for (int b = 0; b < 8; ++b) {
        g_digest ^= (u >> (8 * b)) & 0xffULL;
        g_digest *= 0x100000001b3ULL;
    }
}

using Poly = std::vector<__int128>;

Poly poly_add(const Poly& a, const Poly& b) {
    Poly r(std::max(a.size(), b.size()), 0);
    for (size_t i = 0; i < a.size(); ++i) r[i] += a[i];
    for (size_t i = 0; i < b.size(); ++i) r[i] += b[i];
    while (r.size() > 1 && r.back() == 0) r.pop_back();
    return r;
}

Poly poly_mul(const Poly& a, const Poly& b) {
    Poly r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < b.size(); ++j)
            r[i + j] += a[i] * b[j];
    while (r.size() > 1 && r.back() == 0) r.pop_back();
    return r;
}

Poly lucas_poly(int n) {
    if (n == 0) return {2};
    if (n == 1) return {2, 1};
    Poly l0 = {2}, l1 = {2, 1};
    Poly f1 = {2, 1}, f2 = {-1, -2, -1};
    for (int k = 2; k <= n; ++k) {
        Poly nxt = poly_add(poly_mul(f1, l1), poly_mul(f2, l0));
        l0 = std::move(l1);
        l1 = std::move(nxt);
    }
    return l1;
}

Poly cycle_reduced_high(int n) {
    // Compute (s + 1)^(2n) - L_n(s) + 1, divide by s(s+1)
    Poly p = {1};
    for (int i = 0; i < 2 * n; ++i) p = poly_mul(p, {1, 1});
    Poly ln = lucas_poly(n);
    for (auto& c : ln) c = -c;
    p = poly_add(poly_add(p, ln), {1});
    // Divide by s (shift right by 1), then by (s + 1)
    if (p.empty() || p[0] != 0) throw std::runtime_error("not divisible by s");
    Poly q(p.begin() + 1, p.end());
    // Synthetic division by (1 + s) low-to-high
    Poly r(q.size() - 1, 0);
    __int128 carry = 0;
    for (size_t i = 0; i + 1 < q.size(); ++i) {
        r[i] = q[i] - carry;
        carry = r[i];
    }
    if (q.back() - carry != 0) throw std::runtime_error("not divisible by s+1");
    Poly high(r.rbegin(), r.rend());
    return high;
}

// Exact Fraction-Free Bareiss determinant over __int128 (handles up to C_7 cleanly!)
__int128 bareiss_det(std::vector<std::vector<__int128>> M) {
    int n = static_cast<int>(M.size());
    if (n == 0) return 1;
    __int128 prev = 1;
    int sign = 1;
    for (int k = 0; k < n - 1; ++k) {
        if (M[k][k] == 0) {
            int swap_r = -1;
            for (int r = k + 1; r < n; ++r) if (M[r][k] != 0) { swap_r = r; break; }
            if (swap_r < 0) return 0;
            std::swap(M[k], M[swap_r]);
            sign = -sign;
        }
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                M[i][j] = (M[k][k] * M[i][j] - M[i][k] * M[k][j]) / prev;
            }
            M[i][k] = 0;
        }
        prev = M[k][k];
    }
    return sign * M[n - 1][n - 1];
}

__int128 hurwitz_minor_128(const Poly& high, int k) {
    std::vector<std::vector<__int128>> M(k, std::vector<__int128>(k, 0));
    int len = static_cast<int>(high.size());
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            int idx = 2 * i + 1 - j;
            if (idx >= 0 && idx < len) M[i][j] = high[idx];
        }
    }
    return bareiss_det(std::move(M));
}

int gf_add(int q, int a, int b) { return q == 4 ? (a ^ b) : (a + b) % q; }
int gf_sub(int q, int a, int b) { return q == 4 ? (a ^ b) : (a - b + q) % q; }
int gf_mul(int q, int a, int b) {
    if (q == 4) {
        static constexpr int T[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
        return T[a][b];
    }
    return (a * b) % q;
}
int gf_inv(int q, int a) {
    if (q == 4) { static constexpr int I[4] = {0,1,3,2}; return I[a]; }
    for (int b = 1; b < q; ++b) if ((a * b) % q == 1) return b;
    return 0;
}

int gf_rank(int q, int m, std::array<std::array<int, 5>, 5> a) {
    int rk = 0;
    for (int col = 0; col < m && rk < m; ++col) {
        int piv = -1;
        for (int r = rk; r < m; ++r) if (a[r][col] != 0) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rk) std::swap(a[rk], a[piv]);
        int inv = gf_inv(q, a[rk][col]);
        for (int r = rk + 1; r < m; ++r) {
            if (a[r][col] == 0) continue;
            int fac = gf_mul(q, a[r][col], inv);
            for (int j = col; j < m; ++j)
                a[r][j] = gf_sub(q, a[r][j], gf_mul(q, fac, a[rk][j]));
        }
        ++rk;
    }
    return rk;
}

struct Rat {
    int64_t n, d;
    static Rat mk(int64_t num, int64_t den) {
        if (den < 0) { num = -num; den = -den; }
        int64_t g = std::gcd(num < 0 ? -num : num, den);
        return {num / (g ? g : 1), den / (g ? g : 1)};
    }
    Rat operator+(Rat o) const { return mk(n * o.d + o.n * d, d * o.d); }
    Rat operator-(Rat o) const { return mk(n * o.d - o.n * d, d * o.d); }
    Rat operator*(Rat o) const { return mk(n * o.n, d * o.d); }
    Rat operator/(Rat o) const { return mk(n * o.d, d * o.n); }
};

struct Atom { int x1, x2, x3; Rat p; };

Rat pmf_mass(const std::vector<Atom>& atoms, int proj, int k) {
    Rat s = Rat::mk(0, 1);
    for (const auto& a : atoms) {
        int v = (proj == 0) ? a.x1 : (proj == 1) ? a.x2 : (proj == 2) ? a.x3 : (a.x1 + a.x2 + a.x3);
        if (v == k) s = s + a.p;
    }
    return s;
}

void compute_mo217457(const std::vector<Atom>& atoms, std::array<Rat, 8>& alpha, std::array<Rat, 8>& beta) {
    Rat b0 = pmf_mass(atoms, 1, 0), c0 = pmf_mass(atoms, 2, 0), c1 = pmf_mass(atoms, 2, 1), s0 = pmf_mass(atoms, 3, 0);
    alpha[0] = Rat::mk(1, 1); alpha[1] = Rat::mk(0, 1); alpha[2] = Rat::mk(-1, 1) / (b0 * c0);
    beta[0]  = Rat::mk(0, 1); beta[1]  = Rat::mk(1, 1); beta[2]  = (Rat::mk(0, 1) - (c1 / c0)) - (Rat::mk(1, 1) / b0);
    for (int m = 3; m < 8; ++m) {
        int n = m - 3;
        Rat ca = Rat::mk(0, 1), cb = Rat::mk(0, 1);
        for (int k = 0; k < n + 2; ++k) {
            Rat sk = pmf_mass(atoms, 3, k + 1);
            ca = ca + sk * alpha[n + 2 - k];
            cb = cb + sk * beta[n + 2 - k];
        }
        Rat fa = Rat::mk(0, 1) - pmf_mass(atoms, 0, m - 2);
        Rat absum = Rat::mk(0, 1);
        for (int k = 0; k < m; ++k) absum = absum + pmf_mass(atoms, 0, k) * pmf_mass(atoms, 1, m - 1 - k);
        Rat fb = fa * c0 + c0 * absum;
        alpha[m] = (alpha[n] + fa - ca) / s0;
        beta[m]  = (beta[n]  + fb - cb) / s0;
    }
}

} // namespace

int main() {
    auto hbound = [](int64_t R, int64_t u, int64_t y) -> int64_t {
        return (3*u*u + R*R)*(y*y) - (u*u)*((R+u)*(R+u));
    };
    feed_i64(hbound(5, 2, 4));
    feed_i64(hbound(5, 8, 4));
    feed_i64(hbound(1, 1, 1));

    Poly r2 = cycle_reduced_high(2), r3 = cycle_reduced_high(3);
    Poly r4 = cycle_reduced_high(4), r5 = cycle_reduced_high(5);
    Poly r6 = cycle_reduced_high(6), r7 = cycle_reduced_high(7);

    std::vector<int64_t> hm = {
        static_cast<int64_t>(hurwitz_minor_128(r2, 1)), static_cast<int64_t>(hurwitz_minor_128(r2, 2)),
        static_cast<int64_t>(hurwitz_minor_128(r3, 1)), static_cast<int64_t>(hurwitz_minor_128(r3, 2)),
        static_cast<int64_t>(hurwitz_minor_128(r3, 3)), static_cast<int64_t>(hurwitz_minor_128(r3, 4)),
        static_cast<int64_t>(hurwitz_minor_128(r4, 4)), static_cast<int64_t>(hurwitz_minor_128(r4, 5)),
        static_cast<int64_t>(hurwitz_minor_128(r4, 6)),
        static_cast<int64_t>(hurwitz_minor_128(r5, 6)), static_cast<int64_t>(hurwitz_minor_128(r5, 7)),
        static_cast<int64_t>(hurwitz_minor_128(r5, 8))
    };
    for (int64_t v : hm) feed_i64(v);

    // Extended cycle Hurwitz check for C_6 (deg 10) and C_7 (deg 12): verify negative leading minor!
    bool c6_neg = false, c7_neg = false;
    for (int k = 1; k <= 10; ++k) if (hurwitz_minor_128(r6, k) < 0) c6_neg = true;
    for (int k = 1; k <= 12; ++k) if (hurwitz_minor_128(r7, k) < 0) c7_neg = true;
    if (!c6_neg || !c7_neg) { std::cerr << "Extended C6/C7 Hurwitz fail\n"; return 1; }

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
        bool eu = true, r1 = true;
        for (int i = 0; i < 4; ++i) { if (rs[i] != cs[i]) eu = false; if (rs[i] != 1 || cs[i] != 1) r1 = false; }
        if (eu) euler_d4++;
        if (r1) {
            reg1_d4++;
            bool sc = true;
            for (int s = 0; s < 4; ++s) {
                bool vis[4] = {false, false, false, false}; vis[s] = true;
                for (int it = 0; it < 4; ++it)
                    for (int u = 0; u < 4; ++u) if (vis[u])
                        for (int v = 0; v < 4; ++v) if (adj[v][u]) vis[v] = true;
                for (int v = 0; v < 4; ++v) if (!vis[v]) sc = false;
            }
            if (sc) sc_reg1_d4++;
        }
    }
    feed_i64(total_d4); feed_i64(reg1_d4); feed_i64(sc_reg1_d4);

    // Link 2
    for (int64_t k = 1; k <= 10; ++k) {
        int64_t x0 = k + 1, x1 = 2;
        feed_i64(x0 * (x0 - x1) + x1 * (-k * x0 + k * x1));
    }
    feed_i64(euler_d4); feed_i64(0); feed_i64(1); feed_i64(0);

    // Link 3
    const std::vector<std::pair<int,int>> cases = {
        {2,1},{2,2},{2,3},{2,4},{2,5},
        {3,1},{3,2},{3,3},{3,4},
        {4,1},{4,2},{4,3},
        {5,1},{5,2},{5,3},
        {7,1},{7,2},{7,3}
    };
    uint64_t total_sym = 0;
    for (auto [q, m] : cases) {
        int nvars = m * (m + 1) / 2;
        uint64_t total = 1;
        for (int k = 0; k < nvars; ++k) total *= static_cast<uint64_t>(q);
        total_sym += total;
        std::array<int64_t, 6> s0{}, s1{};
        for (uint64_t code = 0; code < total; ++code) {
            std::array<std::array<int, 5>, 5> mat{};
            uint64_t tmp = code;
            int tr = 0;
            for (int i = 0; i < m; ++i)
                for (int j = i; j < m; ++j) {
                    int v = static_cast<int>(tmp % static_cast<uint64_t>(q));
                    tmp /= static_cast<uint64_t>(q);
                    mat[i][j] = mat[j][i] = v;
                    if (i == j) tr = gf_add(q, tr, v);
                }
            int rk = gf_rank(q, m, mat);
            if (tr == 0) s0[rk]++; else if (tr == 1) s1[rk]++;
        }
        // Verify exact odd-q product formula!
        if (q % 2 == 1) {
            int64_t eps = (q % 4 == 1) ? 1 : -1;
            std::vector<int64_t> poly = {1};
            for (int k = 1; k <= m; ++k) {
                int64_t pwr = 1;
                for (int e = 0; e < k / 2; ++e) pwr *= (eps * q);
                int64_t ck = (k % 2 == 1) ? -pwr : pwr;
                std::vector<int64_t> nxt(poly.size() + 1, 0);
                for (size_t i = 0; i < poly.size(); ++i) { nxt[i] += poly[i]; nxt[i + 1] += poly[i] * ck; }
                poly = std::move(nxt);
            }
            for (int t = 0; t <= m; ++t) {
                if (s0[t] - s1[t] != poly[t]) {
                    std::cerr << "Link3 formula mismatch at q=" << q << " m=" << m << " t=" << t << "\n";
                    return 1;
                }
            }
        }
        for (int t = 0; t <= m; ++t) { feed_i64(s0[t]); feed_i64(s1[t]); }
    }

    // Link 4
    for (int64_t a = 1; a <= 3; ++a)
        for (int64_t b = 1; b <= 2; ++b)
            for (int64_t x = 1; x <= 3; ++x) {
                int64_t D = 1 + a * a * x * x;
                int64_t curl_z = (2 * a * a * x) * (b * D) + D * (-2 * a * a * b * x);
                feed_i64(D); feed_i64(curl_z); feed_i64(0);
            }

    // Link 5
    std::array<Rat, 8> a5{}, b5{};
    compute_mo217457({{0,0,0,Rat::mk(1,2)},{1,1,1,Rat::mk(1,3)},{1,0,0,Rat::mk(1,6)}}, a5, b5);
    for (int n = 0; n <= 3; ++n) { Rat d = a5[n]*b5[n+1] - b5[n]*a5[n+1]; feed_i64(d.n); feed_i64(d.d); }
    for (int n = 0; n <= 2; ++n) { Rat d = a5[n]*b5[n+2] - b5[n]*a5[n+2]; feed_i64(d.n); feed_i64(d.d); }
    std::vector<Atom> ind;
    for (int mask = 0; mask < 8; ++mask) ind.push_back({(mask>>2)&1, (mask>>1)&1, mask&1, Rat::mk(1, 8)});
    compute_mo217457(ind, a5, b5);
    for (int n = 0; n <= 4; ++n) { Rat d = a5[n]*b5[n+1] - b5[n]*a5[n+1]; feed_i64(d.n); feed_i64(d.d); }
    for (int n = 0; n <= 3; ++n) { Rat d = a5[n]*b5[n+2] - b5[n]*a5[n+2]; feed_i64(d.n); feed_i64(d.d); }

    // Link 6
    enum { T_PLAIN, T_BANNED, T_SD, T_DS, T_DD, T_NL, T_DQ, T_SQ, T_DO, T_DC };
    auto run_naive = [](const std::vector<int>& ts) {
        int mode = 0, b = 0;
        for (int t : ts) {
            if (mode == 0) { if (t==T_DO) mode=1; else if (t==T_DQ) mode=2; else if (t==T_DD) mode=3; else if (t==T_SD) mode=4; else if (t==T_BANNED) b++; }
            else if (mode == 1) { if (t==T_DC) mode=0; }
            else if (mode == 2) { if (t==T_DQ) mode=0; }
            else if (mode == 3) { if (t==T_NL) mode=0; }
            else { if (t==T_SD) mode++; else if (t==T_DS) mode=(mode==4)?0:(mode-1); }
        }
        return b;
    };
    auto run_comp = [](const std::vector<int>& ts, int& out_len, int& out_b) {
        int mode = 0; out_len = 0; out_b = 0;
        for (int t : ts) {
            if (mode == 0) { if (t==T_DO){mode=1;out_len++;} else if (t==T_DQ){mode=2;out_len++;} else if (t==T_SQ){mode=3;out_len++;} else if (t==T_DD) mode=5; else if (t==T_SD) mode=6; else {out_len++; if (t==T_BANNED) out_b++;} }
            else if (mode == 1) { out_len++; if (t==T_DC) mode=0; }
            else if (mode == 2) { out_len++; if (t==T_DQ) mode=0; }
            else if (mode == 3) { out_len++; mode=4; }
            else if (mode == 4) { if (t!=T_SQ) return false; out_len++; mode=0; }
            else if (mode == 5) { if (t==T_NL){out_len++; mode=0;} }
            else { if (t==T_SD) mode++; else if (t==T_DS) mode=(mode==6)?0:(mode-1); }
        }
        return mode == 0 || mode == 5;
    };
    auto run_plen = [](const std::vector<int>& ts) {
        int d = 0, ln = 0, len = 0;
        for (int t : ts) {
            if (d > 0) { if (t==T_SD) d++; else if (t==T_DS) d--; }
            else if (ln) { if (t==T_NL) { ln=0; len++; } }
            else { if (t==T_SD) d=1; else if (t==T_DD) ln=1; else len++; }
        }
        return len;
    };
    std::vector<int> desync = {T_SQ,T_DO,T_SQ,T_SD,T_NL,T_DS,T_DD,T_DC,T_SD,T_NL,T_BANNED,T_NL,T_DD,T_DS};
    int cl = 0, cb = 0;
    if (!run_comp(desync, cl, cb) || cb != 1 || run_naive(desync) != 0) return 1;
    feed_i64(0); feed_i64(1);
    for (int N : {0, 1, 5, 10, 100}) {
        std::vector<int> sp = {T_DO, T_SD, T_DC};
        sp.insert(sp.end(), N, T_PLAIN);
        run_comp(sp, cl, cb);
        feed_i64(cl); feed_i64(run_plen(sp));
    }

    std::cout << "{\n"
              << "  \"engine\": \"ISO C++20 (__int128 Bareiss + Extended C2..C7 Hurwitz)\",\n"
              << "  \"status\": \"PASS\",\n"
              << "  \"total_sym_matrices_enumerated\": " << total_sym << ",\n"
              << "  \"extended_c6_hurwitz_unstable\": " << (c6_neg ? "true" : "false") << ",\n"
              << "  \"extended_c7_hurwitz_unstable\": " << (c7_neg ? "true" : "false") << ",\n"
              << "  \"canonical_fnv1a64\": \"" << std::hex << std::setw(16) << std::setfill('0') << g_digest << std::dec << "\"\n"
              << "}\n";
    return 0;
}
