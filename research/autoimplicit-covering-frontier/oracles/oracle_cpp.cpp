// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// ISO C++20 Strict Oracle (-std=c++20 -Wall -Wextra -Werror -O2)

#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {

constexpr uint64_t FNV_OFFSET = 14695981039346656037ULL;
constexpr uint64_t FNV_PRIME = 1099511628211ULL;

inline uint64_t fnv_u64(uint64_t h, uint64_t v) {
    for (int s = 0; s < 64; s += 8) {
        h ^= (v >> s) & 0xFFULL;
        h *= FNV_PRIME;
    }
    return h;
}

inline bool is_prime(uint32_t n) {
    if (n < 2U) return false;
    for (uint32_t d = 2U; d * d <= n; ++d) {
        if (n % d == 0U) return false;
    }
    return true;
}

inline uint64_t isqrt_u64(uint64_t n) {
    uint64_t x = 0, bit = 1ULL << 30;
    while (bit > n) bit >>= 2;
    while (bit != 0) {
        if (n >= x + bit) { n -= x + bit; x = (x >> 1) + bit; }
        else { x >>= 1; }
        bit >>= 2;
    }
    return x;
}

std::pair<std::vector<uint8_t>, uint32_t> build_w(const std::vector<uint32_t>& ps, size_t M) {
    std::vector<uint8_t> w(M, 0);
    uint32_t sum = 0;
    for (size_t u = 0; u < M; ++u) {
        uint32_t c = 0;
        for (uint32_t p : ps) if (u % p == 0) ++c;
        w[u] = static_cast<uint8_t>(c >= 2U ? 2U : c);
        sum += w[u];
    }
    return {w, sum};
}

uint32_t sliding_max(const std::vector<uint8_t>& w, size_t r) {
    if (r == 0) return 0;
    const size_t M = w.size();
    uint32_t cur = 0;
    for (size_t i = 0; i < r; ++i) cur += w[i % M];
    uint32_t best = cur;
    for (size_t u = 1; u < M; ++u) {
        cur = cur - w[u - 1] + w[(u + r - 1) % M];
        if (cur > best) best = cur;
    }
    return best;
}

constexpr int8_t STRASSEN_U[7][4] = {
    { 1, 0, 0, 1}, { 0, 0, 1, 1}, { 1, 0, 0, 0}, { 0, 0, 0, 1},
    { 1, 1, 0, 0}, {-1, 0, 1, 0}, { 0, 1, 0,-1}
};
constexpr int8_t STRASSEN_V[7][4] = {
    { 1, 0, 0, 1}, { 1, 0, 0, 0}, { 0, 1, 0,-1}, {-1, 0, 1, 0},
    { 0, 0, 0, 1}, { 1, 1, 0, 0}, { 0, 0, 1, 1}
};
constexpr int8_t STRASSEN_W[4][7] = {
    {1, 0, 0, 1,-1, 0, 1}, {0, 0, 1, 0, 1, 0, 0},
    {0, 1, 0, 1, 0, 0, 0}, {1,-1, 1, 0, 0, 1, 0}
};
constexpr int8_t LADERMAN_U[23][9] = {
    { 1, 1, 1,-1,-1, 0, 0,-1,-1}, { 1, 0, 0,-1, 0, 0, 0, 0, 0}, { 0, 0, 0, 0, 1, 0, 0, 0, 0},
    {-1, 0, 0, 1, 1, 0, 0, 0, 0}, { 0, 0, 0, 1, 1, 0, 0, 0, 0}, { 1, 0, 0, 0, 0, 0, 0, 0, 0},
    {-1, 0, 0, 0, 0, 0, 1, 1, 0}, {-1, 0, 0, 0, 0, 0, 1, 0, 0}, { 0, 0, 0, 0, 0, 0, 1, 1, 0},
    { 1, 1, 1, 0,-1,-1,-1,-1, 0}, { 0, 0, 0, 0, 0, 0, 0, 1, 0}, { 0, 0,-1, 0, 0, 0, 0, 1, 1},
    { 0, 0, 1, 0, 0, 0, 0, 0,-1}, { 0, 0, 1, 0, 0, 0, 0, 0, 0}, { 0, 0, 0, 0, 0, 0, 0, 1, 1},
    { 0, 0,-1, 0, 1, 1, 0, 0, 0}, { 0, 0, 1, 0, 0,-1, 0, 0, 0}, { 0, 0, 0, 0, 1, 1, 0, 0, 0},
    { 0, 1, 0, 0, 0, 0, 0, 0, 0}, { 0, 0, 0, 0, 0, 1, 0, 0, 0}, { 0, 0, 0, 1, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 0, 1, 0, 0}, { 0, 0, 0, 0, 0, 0, 0, 0, 1}
};
constexpr int8_t LADERMAN_V[23][9] = {
    { 0, 0, 0, 0, 1, 0, 0, 0, 0}, { 0,-1, 0, 0, 1, 0, 0, 0, 0}, {-1, 1, 0, 1,-1,-1,-1, 0, 1},
    { 1,-1, 0, 0, 1, 0, 0, 0, 0}, {-1, 1, 0, 0, 0, 0, 0, 0, 0}, { 1, 0, 0, 0, 0, 0, 0, 0, 0},
    { 1, 0,-1, 0, 0, 1, 0, 0, 0}, { 0, 0, 1, 0, 0,-1, 0, 0, 0}, {-1, 0, 1, 0, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 1, 0, 0, 0}, {-1, 0, 1, 1,-1,-1,-1, 1, 0}, { 0, 0, 0, 0, 1, 0, 1,-1, 0},
    { 0, 0, 0, 0, 1, 0, 0,-1, 0}, { 0, 0, 0, 0, 0, 0, 1, 0, 0}, { 0, 0, 0, 0, 0, 0,-1, 1, 0},
    { 0, 0, 0, 0, 0, 1, 1, 0,-1}, { 0, 0, 0, 0, 0, 1, 0, 0,-1}, { 0, 0, 0, 0, 0, 0,-1, 0, 1},
    { 0, 0, 0, 1, 0, 0, 0, 0, 0}, { 0, 0, 0, 0, 0, 0, 0, 1, 0}, { 0, 0, 1, 0, 0, 0, 0, 0, 0},
    { 0, 1, 0, 0, 0, 0, 0, 0, 0}, { 0, 0, 0, 0, 0, 0, 0, 0, 1}
};
constexpr int8_t LADERMAN_W[9][23] = {
    {0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0},
    {1,0,0,1,1,1,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0},
    {0,0,0,0,0,1,1,0,1,1,0,0,0,1,0,1,0,1,0,0,0,0,0},
    {0,1,1,1,0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0},
    {0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0},
    {0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,0,0},
    {0,0,0,0,0,1,1,1,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0},
    {0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,1,0},
    {0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1}
};

}  // namespace

int main() {
    uint64_t h = FNV_OFFSET;
    std::vector<uint32_t> primes;
    for (uint32_t p = 2; p <= 500; ++p) if (is_prime(p)) primes.push_back(p);

    auto [w3, e3] = build_w({2, 3, 5}, 30);
    auto [w4, e4] = build_w({2, 3, 5, 7}, 210);
    auto [w5, e5] = build_w({2, 3, 5, 7, 11}, 2310);
    auto [w6, e6] = build_w({2, 3, 5, 7, 11, 13}, 30030);

    uint32_t ww3 = (30/2 + 30/3 + 30/5) - e3;
    uint32_t ww4 = (210/2 + 210/3 + 210/5 + 210/7) - e4;
    uint32_t ww5 = (2310/2 + 2310/3 + 2310/5 + 2310/7 + 2310/11) - e5;
    uint32_t ww6 = (30030/2 + 30030/3 + 30030/5 + 30030/7 + 30030/11 + 30030/13) - e6;
    for (uint32_t v : {e3, ww3, e4, ww4, e5, ww5, e6, ww6}) h = fnv_u64(h, v);

    for (uint32_t n = 1; n <= 500; ++n) {
        uint32_t bare = 0, rem3 = 0, rem4 = 0, rem5 = 0, rem6 = 0;
        for (uint32_t p : primes) {
            if (p > n) break;
            uint32_t c = (n + p - 1U) / p;
            bare += c;
            if (p > 5U) rem3 += c;
            if (p > 7U) rem4 += c;
            if (p > 11U) rem5 += c;
            if (p > 13U) rem6 += c;
        }
        uint32_t ub3 = (n >= 5U) ? ((n / 30U) * e3 + sliding_max(w3, n % 30U) + rem3) : bare;
        uint32_t ub4 = (n >= 7U) ? ((n / 210U) * e4 + sliding_max(w4, n % 210U) + rem4) : bare;
        uint32_t ub5 = (n >= 11U) ? ((n / 2310U) * e5 + sliding_max(w5, n % 2310U) + rem5) : bare;
        h = fnv_u64(h, n);
        h = fnv_u64(h, bare);
        h = fnv_u64(h, ub3);
        h = fnv_u64(h, ub4);
        h = fnv_u64(h, ub5);
        if (n <= 320U) {
            uint32_t ub6 = (n >= 13U) ? (sliding_max(w6, n) + rem6) : bare;
            h = fnv_u64(h, ub6);
        }
    }

    constexpr size_t NMAX = 100000;
    std::vector<uint8_t> is_s2(NMAX + 1, 0);
    size_t lim = static_cast<size_t>(isqrt_u64(NMAX));
    for (size_t x = 0; x <= lim; ++x) {
        size_t x2 = x * x;
        for (size_t y = x; y <= lim; ++y) {
            size_t s = x2 + y * y;
            if (s > NMAX) break;
            is_s2[s] = 1;
        }
    }
    uint64_t s2_count = 0;
    for (uint8_t v : is_s2) s2_count += v;
    std::vector<std::array<uint64_t, 3>> records;
    size_t prev = 0, max_gap = 0;
    for (size_t n = 1; n <= NMAX; ++n) {
        if (is_s2[n]) {
            size_t g = n - prev;
            if (g > max_gap) {
                max_gap = g;
                records.push_back({prev, n, g});
            }
            prev = n;
        }
    }
    uint64_t bc_ok = 1;
    for (uint64_t N = 0; N <= NMAX; ++N) {
        uint64_t x = isqrt_u64(N);
        uint64_t y = isqrt_u64(N - x * x) + 1ULL;
        uint64_t M = x * x + y * y;
        uint64_t d = M - N - 1ULL;
        uint64_t d2 = d * d;
        if (!(M > N && d2 * d2 <= 64ULL * N)) { bc_ok = 0; break; }
    }
    h = fnv_u64(h, s2_count);
    h = fnv_u64(h, records.size());
    h = fnv_u64(h, bc_ok);
    for (const auto& rec : records) {
        h = fnv_u64(h, rec[0]);
        h = fnv_u64(h, rec[1]);
        h = fnv_u64(h, rec[2]);
    }

    uint64_t smis = 0, lmis = 0;
    for (int e = 0; e < 4; ++e) {
        int r = e / 2, c = e % 2;
        for (int i = 0; i < 4; ++i) {
            int ia = i / 2, ka = i % 2;
            for (int j = 0; j < 4; ++j) {
                int kb = j / 2, jb = j % 2;
                int expv = (ia == r && jb == c && ka == kb) ? 1 : 0;
                int64_t got = 0;
                for (int m = 0; m < 7; ++m)
                    got += static_cast<int64_t>(STRASSEN_W[e][m]) * STRASSEN_U[m][i] * STRASSEN_V[m][j];
                if (got != expv) ++smis;
                h = fnv_u64(h, static_cast<uint64_t>(got));
            }
        }
    }
    for (int e = 0; e < 9; ++e) {
        int r = e / 3, c = e % 3;
        for (int i = 0; i < 9; ++i) {
            int ia = i / 3, ka = i % 3;
            for (int j = 0; j < 9; ++j) {
                int kb = j / 3, jb = j % 3;
                int expv = (ia == r && jb == c && ka == kb) ? 1 : 0;
                int64_t got = 0;
                for (int m = 0; m < 23; ++m)
                    got += static_cast<int64_t>(LADERMAN_W[e][m]) * LADERMAN_U[m][i] * LADERMAN_V[m][j];
                if (got != expv) ++lmis;
                h = fnv_u64(h, static_cast<uint64_t>(got));
            }
        }
    }
    h = fnv_u64(h, smis);
    h = fnv_u64(h, lmis);

    std::printf("{\"engine\":\"cpp20\",\"digest_fnv1a64\":\"%016llx\",\"s2_count\":%llu,\"records\":%zu,\"strassen_mismatches\":%llu,\"laderman_mismatches\":%llu}\n",
                static_cast<unsigned long long>(h),
                static_cast<unsigned long long>(s2_count),
                records.size(),
                static_cast<unsigned long long>(smis),
                static_cast<unsigned long long>(lmis));
    return (smis == 0 && lmis == 0 && bc_ok == 1) ? 0 : 1;
}
