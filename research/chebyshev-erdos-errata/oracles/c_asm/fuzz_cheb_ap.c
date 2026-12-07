/*
 * C11 Sanitizer & libFuzzer-Compatible Differential Harness for Chebyshev Trace & AP-Free Kernels.
 * Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
 * License: Apache-2.0
 *
 * Compile standalone with UBSan:
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=undefined oracles/c_asm/fuzz_cheb_ap.c -o fuzz_cheb_ap
 * Compile with libFuzzer (Clang):
 *   clang -std=c11 -O2 -DFUZZ_LIBFUZZER -fsanitize=fuzzer,undefined,address oracles/c_asm/fuzz_cheb_ap.c -o fuzz_cheb_ap
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t cheb_c_mod(uint64_t p, uint64_t m, uint64_t x) {
    if (m == 0) return 2 % p;
    if (m == 1) return x % p;
    uint64_t a = 2 % p;
    uint64_t b = x % p;
    for (uint64_t i = 2; i <= m; ++i) {
        uint64_t next = (x * b + p - a) % p;
        a = b;
        b = next;
    }
    return b;
}

static int is_odd_prime(uint64_t n) {
    if (n < 3 || (n % 2) == 0) return 0;
    for (uint64_t d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return 0;
    }
    return 1;
}

static uint64_t cheb_sum_mod(uint64_t p, uint64_t m) {
    uint64_t acc = 0;
    for (uint64_t x = 0; x < p; ++x) {
        acc = (acc + cheb_c_mod(p, m, x)) % p;
    }
    return acc;
}

static uint64_t predicted_cheb_sum(uint64_t p, uint64_t m) {
    int64_t a = (m % (p - 1) == 0) ? -1 : 0;
    int64_t b = (m % (p + 1) == 0) ? 1 : 0;
    int64_t v = ((a + b) % (int64_t)p + (int64_t)p) % (int64_t)p;
    return (uint64_t)v;
}

static int is_ap_free(uint32_t mask, int n, int k) {
    for (int a = 0; a < n; ++a) {
        if (!((mask >> a) & 1u)) continue;
        for (int d = 1; a + (k - 1) * d < n; ++d) {
            int ok = 1;
            for (int j = 1; j < k; ++j) {
                if (!((mask >> (a + j * d)) & 1u)) { ok = 0; break; }
            }
            if (ok) return 0;
        }
    }
    return 1;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 4) return 0;
    uint64_t p_raw = 3 + (data[0] % 120);
    if (is_odd_prime(p_raw)) {
        uint64_t m = 1 + (((uint64_t)data[1] << 4) | (data[2] & 0x0Fu)) % (2 * p_raw + 3);
        uint64_t got = cheb_sum_mod(p_raw, m);
        uint64_t exp = predicted_cheb_sum(p_raw, m);
        if (got != exp) abort();
    }
    int n = 1 + (data[2] % 10);
    uint32_t mask = (((uint32_t)data[0] << 8) | data[3]) & ((1u << n) - 1u);
    /* Monotonicity invariant: 3-AP-free ALWAYS implies 4-AP-free */
    if (is_ap_free(mask, n, 3) && !is_ap_free(mask, n, 4)) abort();
    return 0;
}

#ifndef FUZZ_LIBFUZZER
int main(void) {
    uint32_t state = 0x20261206u;
    uint8_t buf[4];
    for (int i = 0; i < 4096; ++i) {
        state = state * 1664525u + 1013904223u;
        buf[0] = (uint8_t)(state >> 24);
        buf[1] = (uint8_t)(state >> 16);
        buf[2] = (uint8_t)(state >> 8);
        buf[3] = (uint8_t)(state & 0xFFu);
        LLVMFuzzerTestOneInput(buf, 4);
    }
    printf("fuzz_cheb_ap: 4096 deterministic sanitizer/fuzz trials PASSED (0 errors)\n");
    return 0;
}
#endif
