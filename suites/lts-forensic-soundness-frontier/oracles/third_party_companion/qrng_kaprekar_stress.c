/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Classical Third-Party Companion Stress-Tester using MIT-licensed
 * `third_party/quantum_rng` (quantum-circuit-inspired classical PRNG;
 * strictly outside the Lean 4 trust base; NOT hardware quantum entropy).
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "quantum_rng.h"

static void adj_rs(int r, int s, int32_t a[10]) {
    memset(a, 0, 10 * sizeof(int32_t));
    a[10 - s] += 1; a[9 - s] -= 1; a[r - 1] += 1; a[r] -= 1;
}

static bool kap_step(const uint32_t h[10], uint32_t out[10]) {
    uint32_t L[11] = {0}, U[11] = {0};
    for (int k = 1; k <= 10; ++k) {
        L[k] = L[k - 1] + h[k - 1];
        U[k] = U[k - 1] + h[10 - k];
    }
    uint32_t w = L[10], m = w / 2, p = w % 2;
    uint32_t C[10] = {0};
    for (int d = 1; d <= 9; ++d) {
        uint32_t best = 0;
        for (int y = 0; y <= 9 - d; ++y) {
            uint32_t v = U[10 - d - y] < L[y + 1] ? U[10 - d - y] : L[y + 1];
            if (m < v) v = m;
            if (v > best) best = v;
        }
        C[d] = best;
    }
    uint32_t c[10];
    c[0] = m - C[1];
    for (int d = 1; d <= 8; ++d) c[d] = C[d] - C[d + 1];
    c[9] = C[9];
    int r = 0, s = 0;
    for (int d = 1; d <= 9; ++d) if (c[d] > 0) { if (!r) r = d; s = d; }
    if (r == 0 || (r == 1 && s == 1 && c[1] == 1)) return false;
    int32_t a[10];
    adj_rs(r, s, a);
    int32_t base[10] = {
        (int32_t)c[9], (int32_t)(c[1]+c[8]), (int32_t)(c[2]+c[7]),
        (int32_t)(c[3]+c[6]), (int32_t)(c[4]+c[5]), (int32_t)(c[4]+c[5]),
        (int32_t)(c[3]+c[6]), (int32_t)(c[2]+c[7]), (int32_t)(c[1]+c[8]),
        (int32_t)(c[9] + 2*c[0] + p)
    };
    for (int i = 0; i < 10; ++i) out[i] = (uint32_t)(base[i] + a[i]);
    return true;
}

static void kap_int_direct(uint64_t x, int width, uint32_t out[10]) {
    uint8_t ds[20];
    for (int i = 0; i < width; ++i) { ds[i] = (uint8_t)(x % 10); x /= 10; }
    for (int i = 1; i < width; ++i) {
        uint8_t k = ds[i]; int j = i - 1;
        while (j >= 0 && ds[j] > k) { ds[j + 1] = ds[j]; j--; }
        ds[j + 1] = k;
    }
    uint64_t asc = 0, desc = 0;
    for (int i = 0; i < width; ++i) asc = asc * 10 + ds[i];
    for (int i = width - 1; i >= 0; --i) desc = desc * 10 + ds[i];
    uint64_t diff = desc - asc;
    memset(out, 0, 10 * sizeof(uint32_t));
    for (int i = 0; i < width; ++i) { out[diff % 10]++; diff /= 10; }
}

int main(void) {
    const uint8_t seed[] = "lts-forensic-soundness-frontier-2026";
    qrng_ctx *ctx = NULL;
    if (qrng_init(&ctx, seed, sizeof(seed) - 1) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed\n");
        return 1;
    }
    uint64_t tested = 0, mismatches = 0;
    uint64_t first_word = 0;
    for (int width = 2; width <= 18; ++width) {
        uint64_t pow10 = 1;
        for (int i = 0; i < width; ++i) pow10 *= 10;
        int samples = (width <= 17) ? 3000 : 2000;
        for (int s = 0; s < samples; ++s) {
            uint64_t w = qrng_uint64(ctx);
            if (tested == 0) first_word = w;
            uint64_t x = w % pow10;
            uint32_t h[10] = {0}, direct[10], got[10];
            uint64_t tmp = x;
            for (int i = 0; i < width; ++i) { h[tmp % 10]++; tmp /= 10; }
            kap_int_direct(x, width, direct);
            bool ok = kap_step(h, got);
            if (!ok) {
                bool is_zero = (direct[0] == (uint32_t)width);
                bool is_drop = (direct[0] == 1 && direct[9] == (uint32_t)(width - 1));
                if (!is_zero && !is_drop) mismatches++;
            } else if (memcmp(got, direct, sizeof(got)) != 0) {
                mismatches++;
            }
            tested++;
        }
    }
    qrng_free(ctx);
    printf("{\n"
           "  \"oracle\": \"classical-quantum-rng-companion-outside-lean-trust-base\",\n"
           "  \"prng_engine\": \"third_party/quantum_rng (MIT, classical deterministic seeded)\",\n"
           "  \"seed\": \"lts-forensic-soundness-frontier-2026\",\n"
           "  \"first_u64_hex\": \"0x%016llx\",\n"
           "  \"samples_tested\": %llu,\n"
           "  \"mismatches\": %llu,\n"
           "  \"all_passed\": %s\n"
           "}\n",
           (unsigned long long)first_word,
           (unsigned long long)tested,
           (unsigned long long)mismatches,
           mismatches == 0 ? "true" : "false");
    return mismatches == 0 ? 0 : 1;
}
