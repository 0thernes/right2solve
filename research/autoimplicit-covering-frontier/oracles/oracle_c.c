/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */
/* ISO C11 Strict Oracle (-std=c11 -Wall -Wextra -Werror -O2) */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t fnv_u64(uint64_t h, uint64_t v) {
    for (int s = 0; s < 64; s += 8) {
        h ^= (v >> s) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int is_prime(uint32_t n) {
    if (n < 2U) return 0;
    for (uint32_t d = 2U; d * d <= n; ++d) {
        if (n % d == 0U) return 0;
    }
    return 1;
}

static uint32_t isqrt_u64(uint64_t n) {
    uint64_t x = 0, bit = 1ULL << 30;
    while (bit > n) bit >>= 2;
    while (bit != 0) {
        if (n >= x + bit) {
            n -= x + bit;
            x = (x >> 1) + bit;
        } else {
            x >>= 1;
        }
        bit >>= 2;
    }
    return (uint32_t)x;
}

static uint32_t build_w(const uint32_t *ps, int k, uint32_t M, uint8_t *w) {
    uint32_t sum = 0;
    for (uint32_t u = 0; u < M; ++u) {
        uint32_t c = 0;
        for (int j = 0; j < k; ++j) {
            if (u % ps[j] == 0U) ++c;
        }
        w[u] = (uint8_t)(c >= 2U ? 2U : c);
        sum += w[u];
    }
    return sum;
}

static uint32_t sliding_max(const uint8_t *w, uint32_t M, uint32_t r) {
    if (r == 0U) return 0U;
    uint32_t cur = 0;
    for (uint32_t i = 0; i < r; ++i) cur += w[i % M];
    uint32_t best = cur;
    for (uint32_t u = 1; u < M; ++u) {
        cur = cur - w[u - 1] + w[(u + r - 1) % M];
        if (cur > best) best = cur;
    }
    return best;
}

static const int8_t STRASSEN_U[7][4] = {
    { 1, 0, 0, 1}, { 0, 0, 1, 1}, { 1, 0, 0, 0}, { 0, 0, 0, 1},
    { 1, 1, 0, 0}, {-1, 0, 1, 0}, { 0, 1, 0,-1}
};
static const int8_t STRASSEN_V[7][4] = {
    { 1, 0, 0, 1}, { 1, 0, 0, 0}, { 0, 1, 0,-1}, {-1, 0, 1, 0},
    { 0, 0, 0, 1}, { 1, 1, 0, 0}, { 0, 0, 1, 1}
};
static const int8_t STRASSEN_W[4][7] = {
    {1, 0, 0, 1,-1, 0, 1},
    {0, 0, 1, 0, 1, 0, 0},
    {0, 1, 0, 1, 0, 0, 0},
    {1,-1, 1, 0, 0, 1, 0}
};

static const int8_t LADERMAN_U[23][9] = {
    { 1, 1, 1,-1,-1, 0, 0,-1,-1},
    { 1, 0, 0,-1, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 1, 0, 0, 0, 0},
    {-1, 0, 0, 1, 1, 0, 0, 0, 0},
    { 0, 0, 0, 1, 1, 0, 0, 0, 0},
    { 1, 0, 0, 0, 0, 0, 0, 0, 0},
    {-1, 0, 0, 0, 0, 0, 1, 1, 0},
    {-1, 0, 0, 0, 0, 0, 1, 0, 0},
    { 0, 0, 0, 0, 0, 0, 1, 1, 0},
    { 1, 1, 1, 0,-1,-1,-1,-1, 0},
    { 0, 0, 0, 0, 0, 0, 0, 1, 0},
    { 0, 0,-1, 0, 0, 0, 0, 1, 1},
    { 0, 0, 1, 0, 0, 0, 0, 0,-1},
    { 0, 0, 1, 0, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 0, 0, 1, 1},
    { 0, 0,-1, 0, 1, 1, 0, 0, 0},
    { 0, 0, 1, 0, 0,-1, 0, 0, 0},
    { 0, 0, 0, 0, 1, 1, 0, 0, 0},
    { 0, 1, 0, 0, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 1, 0, 0, 0},
    { 0, 0, 0, 1, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 0, 1, 0, 0},
    { 0, 0, 0, 0, 0, 0, 0, 0, 1}
};

static const int8_t LADERMAN_V[23][9] = {
    { 0, 0, 0, 0, 1, 0, 0, 0, 0},
    { 0,-1, 0, 0, 1, 0, 0, 0, 0},
    {-1, 1, 0, 1,-1,-1,-1, 0, 1},
    { 1,-1, 0, 0, 1, 0, 0, 0, 0},
    {-1, 1, 0, 0, 0, 0, 0, 0, 0},
    { 1, 0, 0, 0, 0, 0, 0, 0, 0},
    { 1, 0,-1, 0, 0, 1, 0, 0, 0},
    { 0, 0, 1, 0, 0,-1, 0, 0, 0},
    {-1, 0, 1, 0, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 1, 0, 0, 0},
    {-1, 0, 1, 1,-1,-1,-1, 1, 0},
    { 0, 0, 0, 0, 1, 0, 1,-1, 0},
    { 0, 0, 0, 0, 1, 0, 0,-1, 0},
    { 0, 0, 0, 0, 0, 0, 1, 0, 0},
    { 0, 0, 0, 0, 0, 0,-1, 1, 0},
    { 0, 0, 0, 0, 0, 1, 1, 0,-1},
    { 0, 0, 0, 0, 0, 1, 0, 0,-1},
    { 0, 0, 0, 0, 0, 0,-1, 0, 1},
    { 0, 0, 0, 1, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 0, 0, 1, 0},
    { 0, 0, 1, 0, 0, 0, 0, 0, 0},
    { 0, 1, 0, 0, 0, 0, 0, 0, 0},
    { 0, 0, 0, 0, 0, 0, 0, 0, 1}
};

static const int8_t LADERMAN_W[9][23] = {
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

int main(void) {
    uint64_t h = 14695981039346656037ULL;
    uint32_t primes[128];
    int nprimes = 0;
    for (uint32_t p = 2; p <= 500; ++p) {
        if (is_prime(p)) primes[nprimes++] = p;
    }

    const uint32_t p3[3] = {2, 3, 5};
    const uint32_t p4[4] = {2, 3, 5, 7};
    const uint32_t p5[5] = {2, 3, 5, 7, 11};
    const uint32_t p6[6] = {2, 3, 5, 7, 11, 13};
    uint8_t w3[30], w4[210], w5[2310];
    uint8_t *w6 = (uint8_t *)malloc(30030);
    if (!w6) return 2;

    uint32_t E3 = build_w(p3, 3, 30, w3);
    uint32_t E4 = build_w(p4, 4, 210, w4);
    uint32_t E5 = build_w(p5, 5, 2310, w5);
    uint32_t E6 = build_w(p6, 6, 30030, w6);

    uint32_t W3 = (30/2 + 30/3 + 30/5) - E3;
    uint32_t W4 = (210/2 + 210/3 + 210/5 + 210/7) - E4;
    uint32_t W5 = (2310/2 + 2310/3 + 2310/5 + 2310/7 + 2310/11) - E5;
    uint32_t W6 = (30030/2 + 30030/3 + 30030/5 + 30030/7 + 30030/11 + 30030/13) - E6;

    uint32_t hdr[8] = {E3, W3, E4, W4, E5, W5, E6, W6};
    for (int i = 0; i < 8; ++i) h = fnv_u64(h, hdr[i]);

    for (uint32_t n = 1; n <= 500; ++n) {
        uint32_t bare = 0, rem3 = 0, rem4 = 0, rem5 = 0, rem6 = 0;
        for (int i = 0; i < nprimes && primes[i] <= n; ++i) {
            uint32_t p = primes[i];
            uint32_t c = (n + p - 1U) / p;
            bare += c;
            if (p > 5U) rem3 += c;
            if (p > 7U) rem4 += c;
            if (p > 11U) rem5 += c;
            if (p > 13U) rem6 += c;
        }
        uint32_t ub3 = (n >= 5U) ? ((n / 30U) * E3 + sliding_max(w3, 30U, n % 30U) + rem3) : bare;
        uint32_t ub4 = (n >= 7U) ? ((n / 210U) * E4 + sliding_max(w4, 210U, n % 210U) + rem4) : bare;
        uint32_t ub5 = (n >= 11U) ? ((n / 2310U) * E5 + sliding_max(w5, 2310U, n % 2310U) + rem5) : bare;
        h = fnv_u64(h, n);
        h = fnv_u64(h, bare);
        h = fnv_u64(h, ub3);
        h = fnv_u64(h, ub4);
        h = fnv_u64(h, ub5);
        if (n <= 320U) {
            uint32_t ub6 = (n >= 13U) ? (sliding_max(w6, 30030U, n) + rem6) : bare;
            h = fnv_u64(h, ub6);
        }
    }
    free(w6);

    /* Workload B: Erdos #222 */
    const uint32_t NMAX = 100000U;
    uint8_t *is_s2 = (uint8_t *)calloc(NMAX + 1U, 1U);
    if (!is_s2) return 2;
    uint32_t lim = isqrt_u64(NMAX);
    for (uint32_t x = 0; x <= lim; ++x) {
        uint32_t x2 = x * x;
        for (uint32_t y = x; y <= lim; ++y) {
            uint32_t s = x2 + y * y;
            if (s > NMAX) break;
            is_s2[s] = 1;
        }
    }
    uint32_t s2_count = 0;
    for (uint32_t n = 0; n <= NMAX; ++n) s2_count += is_s2[n];
    uint32_t rec_a[64], rec_b[64], rec_g[64];
    uint32_t nrec = 0, prev = 0, max_gap = 0;
    for (uint32_t n = 1; n <= NMAX; ++n) {
        if (is_s2[n]) {
            uint32_t g = n - prev;
            if (g > max_gap) {
                max_gap = g;
                rec_a[nrec] = prev;
                rec_b[nrec] = n;
                rec_g[nrec] = g;
                ++nrec;
            }
            prev = n;
        }
    }
    free(is_s2);
    uint64_t bc_ok = 1;
    for (uint64_t N = 0; N <= NMAX; ++N) {
        uint64_t x = isqrt_u64(N);
        uint64_t y = (uint64_t)isqrt_u64(N - x * x) + 1ULL;
        uint64_t M = x * x + y * y;
        uint64_t d = M - N - 1ULL;
        uint64_t d2 = d * d;
        if (!(M > N && d2 * d2 <= 64ULL * N)) {
            bc_ok = 0;
            break;
        }
    }
    h = fnv_u64(h, s2_count);
    h = fnv_u64(h, nrec);
    h = fnv_u64(h, bc_ok);
    for (uint32_t i = 0; i < nrec; ++i) {
        h = fnv_u64(h, rec_a[i]);
        h = fnv_u64(h, rec_b[i]);
        h = fnv_u64(h, rec_g[i]);
    }

    /* Workload C: Strassen & Laderman */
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
                    got += (int64_t)STRASSEN_W[e][m] * (int64_t)STRASSEN_U[m][i] * (int64_t)STRASSEN_V[m][j];
                if (got != expv) ++smis;
                h = fnv_u64(h, (uint64_t)got);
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
                    got += (int64_t)LADERMAN_W[e][m] * (int64_t)LADERMAN_U[m][i] * (int64_t)LADERMAN_V[m][j];
                if (got != expv) ++lmis;
                h = fnv_u64(h, (uint64_t)got);
            }
        }
    }
    h = fnv_u64(h, smis);
    h = fnv_u64(h, lmis);

    printf("{\"engine\":\"c11\",\"digest_fnv1a64\":\"%016llx\",\"s2_count\":%u,\"records\":%u,\"strassen_mismatches\":%llu,\"laderman_mismatches\":%llu}\n",
           (unsigned long long)h, s2_count, nrec,
           (unsigned long long)smis, (unsigned long long)lmis);
    return (smis == 0 && lmis == 0 && bc_ok == 1) ? 0 : 1;
}
