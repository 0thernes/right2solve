/* SPDX-License-Identifier: Apache-2.0 */
/* ISO C11 + x86-64 NASM Assembly verification oracle for lts-forensic-errata-frontier. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t asm_modmul_u64(uint64_t a, uint64_t b, uint64_t m);
extern uint64_t asm_powmod_u64(uint64_t base, uint64_t exp, uint64_t m);

static int is_prime(uint64_t n) {
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if (n % 2 == 0 || n % 3 == 0) return 0;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

static uint64_t compute_w4_asm(uint64_t p, uint64_t *row) {
    for (uint64_t i = 0; i < p; ++i) row[i] = 0;
    row[0] = 1;
    uint64_t total = 0;
    for (uint64_t s = 1; s < p; ++s) {
        for (uint64_t k = s; k >= 1; --k) {
            uint64_t v = row[k] + row[k - 1];
            if (v >= p) v -= p;
            row[k] = v;
        }
        uint64_t f4 = 0;
        for (uint64_t k = 0; k <= s; ++k) {
            uint64_t c2 = asm_modmul_u64(row[k], row[k], p);
            uint64_t c4 = asm_modmul_u64(c2, c2, p);
            f4 += c4;
            if (f4 >= p) f4 -= p;
        }
        uint64_t inv = asm_powmod_u64(s, p - 2, p);
        uint64_t inv2 = asm_modmul_u64(inv, inv, p);
        uint64_t term = asm_modmul_u64(inv2, f4, p);
        total += term;
        if (total >= p) total -= p;
    }
    return total;
}

int main(void) {
    const uint64_t max_p = 5000;
    uint64_t *row = (uint64_t *)calloc(max_p + 1, sizeof(uint64_t));
    if (!row) return 1;

    uint64_t vanishing[128];
    size_t v_count = 0;
    size_t p_count = 0;
    uint64_t small_p[15];
    uint64_t small_w[15];

    /* Exact assembly kernel self-test against verified 128-bit modular identities */
    if (asm_modmul_u64(1234567890123ULL, 9876543210987ULL, 1000000007ULL) != 23973268ULL) {
        fprintf(stderr, "ASM modmul self-test failed!\n");
        free(row);
        return 2;
    }
    if (asm_powmod_u64(3ULL, 1000000005ULL, 1000000007ULL) != 333333336ULL) {
        fprintf(stderr, "ASM powmod self-test failed!\n");
        free(row);
        return 3;
    }

    for (uint64_t p = 2; p <= max_p; ++p) {
        if (is_prime(p)) {
            uint64_t w = compute_w4_asm(p, row);
            if (p_count < 15) {
                small_p[p_count] = p;
                small_w[p_count] = w;
            }
            if (w == 0 && v_count < 128) {
                vanishing[v_count++] = p;
            }
            p_count++;
        }
    }

    printf("{\n");
    printf("  \"oracle\": \"c11-x64-nasm-1.0.0\",\n");
    printf("  \"max_prime\": %llu,\n", (unsigned long long)max_p);
    printf("  \"primes_scanned\": %zu,\n", p_count);
    printf("  \"w4_vanishing_primes\": [");
    for (size_t i = 0; i < v_count; ++i) {
        if (i > 0) printf(", ");
        printf("%llu", (unsigned long long)vanishing[i]);
    }
    printf("],\n");
    printf("  \"w4_small_primes\": {\n");
    for (size_t i = 0; i < 15; ++i) {
        printf("    \"%llu\": %llu%s\n",
               (unsigned long long)small_p[i],
               (unsigned long long)small_w[i],
               (i + 1 < 15) ? "," : "");
    }
    printf("  },\n");
    printf("  \"asm_kernel_selftest_ok\": true\n");
    printf("}\n");

    free(row);
    return 0;
}
