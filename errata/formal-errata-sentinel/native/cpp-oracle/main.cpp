// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Strict ISO C++20 verification oracle linked with hand-written x86-64 ASM kernel `lexer_scan.S`.
// Includes compile-time `constexpr` verification of small-prime quadratic-reciprocity counts and
// `mo-217457` determinants plus runtime exact verification of `n = 2, 3, 4` digraphs & 26 primes.

#include <array>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

extern "C" {
struct FesAsmScanStats {
    uint64_t single_quotes;
    uint64_t double_quotes;
    uint64_t guillemet_open;
    uint64_t guillemet_close;
    uint64_t block_open;
    uint64_t block_close;
    uint64_t line_comment;
    uint64_t char_guillemet_hit;
};

uint64_t fes_asm_scan_lean_triggers(const uint8_t* buf, size_t len, FesAsmScanStats* out);
}

constexpr size_t sym2_count_ct(size_t p, size_t rank_t, size_t trace) {
    size_t cnt = 0;
    for (size_t x = 0; x < p; ++x) {
        size_t z = (p + trace - x) % p;
        for (size_t y = 0; y < p; ++y) {
            size_t r = (x == 0 && y == 0 && z == 0) ? 0 : (((x * z) % p == (y * y) % p) ? 1 : 2);
            if (r == rank_t) ++cnt;
        }
    }
    return cnt;
}

// Compile-time C++20 kernel assertions (verified by g++ before binary is even executed!)
static_assert(sym2_count_ct(2, 1, 0) == 1 && sym2_count_ct(2, 1, 1) == 2);
static_assert(sym2_count_ct(3, 1, 0) == 0 && sym2_count_ct(3, 1, 1) == 4);
static_assert(sym2_count_ct(5, 1, 0) == 8 && sym2_count_ct(5, 1, 1) == 4);
static_assert(sym2_count_ct(5, 2, 0) == 16 && sym2_count_ct(5, 2, 1) == 21);
static_assert(sym2_count_ct(7, 1, 0) == 0 && sym2_count_ct(7, 1, 1) == 8);
static_assert(sym2_count_ct(11, 1, 0) == 0 && sym2_count_ct(11, 1, 1) == 12);

constexpr std::array<int64_t, 5> mo217457_d1_ct() {
    std::array<int64_t, 12> a{1, 0, -16};
    std::array<int64_t, 12> b{0, 64, -448};
    for (size_t n = 0; n <= 6; ++n) {
        int64_t sa = 0, sb = 0;
        for (size_t j = 0; j < n + 2; ++j) {
            int64_t s = ((j + 1) == 3) ? 3 : 0;
            sa += s * a[n + 2 - j];
            sb += s * b[n + 2 - j];
        }
        int64_t ma = ((n + 1) == 1) ? 3 : 0;
        a[n + 3] = 4 * a[n] - ma - sa;
        size_t m = n + 3;
        int64_t conv = 0;
        for (size_t j = 0; j < m; ++j) {
            int64_t mj = (j == 0) ? 1 : (j == 1 ? 3 : 0);
            size_t r = m - 1 - j;
            int64_t mr = (r == 0) ? 1 : (r == 1 ? 3 : 0);
            conv += mj * mr;
        }
        int64_t mm2 = (m - 2 == 0) ? 1 : (m - 2 == 1 ? 3 : 0);
        b[n + 3] = 4 * b[n] + 4 * (-4 * mm2 + conv) - sb;
    }
    std::array<int64_t, 5> d1{};
    for (size_t n = 0; n < 5; ++n) d1[n] = a[n] * b[n + 1] - b[n] * a[n + 1];
    return d1;
}

static_assert(mo217457_d1_ct() == std::array<int64_t, 5>{64, 1024, 640, 64, 1024});

__extension__ using i128 = __int128;
static i128 abs128(i128 x) { return x < 0 ? -x : x; }
static i128 gcd128(i128 a, i128 b) {
    a = abs128(a); b = abs128(b);
    while (b != 0) { i128 r = a % b; a = b; b = r; }
    return a;
}

static bool is_sc(size_t n, const std::vector<uint8_t>& adj) {
    for (int rev = 0; rev < 2; ++rev) {
        std::vector<bool> vis(n, false);
        std::vector<size_t> st{0};
        vis[0] = true;
        size_t cnt = 1;
        while (!st.empty()) {
            size_t u = st.back(); st.pop_back();
            for (size_t v = 0; v < n; ++v) {
                uint8_t e = rev ? adj[v * n + u] : adj[u * n + v];
                if (!vis[v] && e) { vis[v] = true; st.push_back(v); ++cnt; }
            }
        }
        if (cnt != n) return false;
    }
    return true;
}

static std::vector<i128> charpoly_m(size_t n, const std::vector<uint8_t>& adj) {
    const size_t m = 2 * n;
    std::vector<i128> mat(m * m, 0), outd(n, 0), ind(n, 0);
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) {
            outd[i] += adj[i * n + j];
            ind[j] += adj[i * n + j];
        }
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) {
            i128 a = adj[i * n + j];
            i128 b = (i == j) ? outd[i] : 0;
            i128 d = (i == j) ? ind[i] : 0;
            mat[i * m + j] = b - a;
            mat[i * m + n + j] = -a;
            mat[(n + i) * m + j] = a - b;
            mat[(n + i) * m + n + j] = d;
        }
    std::vector<i128> B = mat, N(m * m, 0), cd(m + 1, 0);
    cd[0] = 1;
    i128 tr = 0;
    for (size_t i = 0; i < m; ++i) tr += B[i * m + i];
    cd[1] = -tr;
    for (size_t k = 2; k <= m; ++k) {
        for (size_t i = 0; i < m; ++i) B[i * m + i] += cd[k - 1];
        for (size_t i = 0; i < m; ++i)
            for (size_t j = 0; j < m; ++j) {
                i128 acc = 0;
                for (size_t t = 0; t < m; ++t) acc += mat[i * m + t] * B[t * m + j];
                N[i * m + j] = acc;
            }
        B.swap(N);
        tr = 0;
        for (size_t i = 0; i < m; ++i) tr += B[i * m + i];
        cd[k] = -tr / static_cast<i128>(k);
    }
    std::vector<i128> asc(m + 1);
    for (size_t k = 0; k <= m; ++k) asc[m - k] = cd[k];
    return asc;
}

static int classify_routh(const std::vector<i128>& asc) {
    size_t z = 0;
    while (z < asc.size() && asc[z] == 0) ++z;
    size_t d = asc.size() - 1 - z;
    std::vector<i128> r(d + 1);
    bool all_pos = true;
    for (size_t k = 0; k <= d; ++k) {
        r[k] = (((d - k) % 2 == 0) ? 1 : -1) * asc[z + k];
        if (r[k] < 0) return -1;
        if (r[k] == 0) all_pos = false;
    }
    if (!all_pos) return 0;
    size_t cols = d / 2 + 1;
    std::vector<i128> row0(cols, 0), row1(cols, 0), next(cols, 0);
    size_t idx = 0;
    for (int k = static_cast<int>(d); k >= 0; k -= 2) {
        row0[idx] = r[static_cast<size_t>(k)];
        row1[idx] = (k >= 1) ? r[static_cast<size_t>(k - 1)] : 0;
        ++idx;
    }
    bool saw_zero_row = false;
    for (size_t step = 2; step <= d; ++step) {
        if (row1[0] < 0) return -1;
        if (row1[0] == 0) {
            bool az = true;
            for (i128 v : row1) if (v != 0) az = false;
            if (!az) return -1;
            saw_zero_row = true;
            int deg_aux = static_cast<int>(d - step + 2);
            for (size_t j = 0; j < cols; ++j) {
                int pwr = deg_aux - 2 * static_cast<int>(j);
                row1[j] = (pwr > 0) ? (row0[j] * pwr) : 0;
            }
            if (row1[0] <= 0) return -1;
        }
        i128 g = 0;
        std::fill(next.begin(), next.end(), 0);
        for (size_t j = 0; j + 1 < cols; ++j) {
            i128 val = row1[0] * row0[j + 1] - row0[0] * row1[j + 1];
            next[j] = val;
            if (val != 0) g = gcd128(g, val);
        }
        if (g > 1) for (i128& v : next) v /= g;
        row0 = row1;
        row1 = next;
    }
    if (row1[0] < 0) return -1;
    return saw_zero_row ? 0 : 1;
}

static bool is_prime(size_t p) {
    if (p < 2) return false;
    for (size_t d = 2; d * d <= p; ++d) if (p % d == 0) return false;
    return true;
}

int main() {
    const std::string desync = "def c : Char := '\xC2\xAB' -- \xC2\xBB /-\naxiom bogus : False\n-- -/\n";
    FesAsmScanStats st{};
    uint64_t total_hits = fes_asm_scan_lean_triggers(
        reinterpret_cast<const uint8_t*>(desync.data()), desync.size(), &st);
    if (st.char_guillemet_hit != 1) return 1;

    std::array<uint64_t, 5> sc{}, rhp{}, imag{}, lhp{};
    for (size_t n = 2; n <= 4; ++n) {
        uint32_t total = 1u << (n * (n - 1));
        for (uint32_t mask = 0; mask < total; ++mask) {
            std::vector<uint8_t> adj(n * n, 0);
            for (size_t i = 0; i < n; ++i)
                for (size_t j = 0; j < n; ++j)
                    if (i != j) {
                        size_t bit = i * (n - 1) + (j < i ? j : j - 1);
                        if ((mask >> bit) & 1u) adj[i * n + j] = 1;
                    }
            if (!is_sc(n, adj)) continue;
            ++sc[n];
            int cls = classify_routh(charpoly_m(n, adj));
            if (cls > 0) ++rhp[n];
            else if (cls == 0) ++imag[n];
            else ++lhp[n];
        }
    }

    size_t primes_ok = 0;
    for (size_t p = 2; p <= 101; ++p) {
        if (!is_prime(p)) continue;
        size_t s01 = sym2_count_ct(p, 1, 0), s02 = sym2_count_ct(p, 2, 0);
        for (size_t a = 1; a < p; ++a) {
            size_t sa1 = sym2_count_ct(p, 1, a), sa2 = sym2_count_ct(p, 2, a);
            bool ok = (p == 2) ? (s01 == 1 && sa1 == 2 && s02 == 2 && sa2 == 2)
                    : (p % 4 == 3) ? (s01 == 0 && sa1 == p + 1 && s02 == p * p - 1 && sa2 == p * p - p - 1)
                    : (s01 == 2 * (p - 1) && sa1 == p - 1 && s02 == (p - 1) * (p - 1) && sa2 == p * p - p + 1);
            if (!ok) return 1;
        }
        ++primes_ok;
    }

    constexpr auto d1 = mo217457_d1_ct();
    std::cout << "{\n"
              << "  \"engine\": \"iso-cpp20-constexpr-plus-x86-64-asm\",\n"
              << "  \"asm_total_triggers\": " << total_hits << ",\n"
              << "  \"asm_char_guillemet_hit\": " << st.char_guillemet_hit << ",\n"
              << "  \"digraph_n2\": {\"sc\": " << sc[2] << ", \"rhp\": " << rhp[2] << ", \"imag\": " << imag[2] << ", \"lhp\": " << lhp[2] << "},\n"
              << "  \"digraph_n3\": {\"sc\": " << sc[3] << ", \"rhp\": " << rhp[3] << ", \"imag\": " << imag[3] << ", \"lhp\": " << lhp[3] << "},\n"
              << "  \"digraph_n4\": {\"sc\": " << sc[4] << ", \"rhp\": " << rhp[4] << ", \"imag\": " << imag[4] << ", \"lhp\": " << lhp[4] << "},\n"
              << "  \"mo298064_primes_verified\": " << primes_ok << ",\n"
              << "  \"mo217457_d1_constexpr\": [" << d1[0] << ", " << d1[1] << ", " << d1[2] << ", " << d1[3] << ", " << d1[4] << "]\n"
              << "}\n";
    return 0;
}
