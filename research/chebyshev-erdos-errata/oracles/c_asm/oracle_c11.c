/*
 * ISO C11 + Hand-Written x86-64 NASM Assembly Independent Oracle
 * Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
 * License: Apache-2.0
 *
 * Compile with:
 *   nasm -f win64 cheb_ap_kernel.asm -o cheb_ap_kernel.obj
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror oracle_c11.c cheb_ap_kernel.obj -o oracle_c11.exe
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t cheb_c_mod_asm(uint64_t p, uint64_t m, uint64_t x);
extern uint64_t has_ap3_mask_asm(uint64_t n, uint64_t mask);

static uint64_t cheb_c_mod_c(uint64_t p, uint64_t m, uint64_t x) {
    if (p == 0) return 0;
    uint64_t a = 2 % p;
    if (m == 0) return a;
    uint64_t xr = x % p;
    uint64_t b = xr;
    for (uint64_t k = 1; k < m; ++k) {
        uint64_t next = (xr * b + p - a) % p;
        a = b;
        b = next;
    }
    return b;
}

static uint64_t predicted_cheb_sum(uint64_t p, uint64_t m) {
    int64_t v = 0;
    if (m % (p - 1) == 0) v -= 1;
    if (m % (p + 1) == 0) v += 1;
    int64_t mod = v % (int64_t)p;
    if (mod < 0) mod += (int64_t)p;
    return (uint64_t)mod;
}

static int has_ap_k_c(uint64_t k, uint64_t n, uint64_t mask) {
    for (uint64_t a = 0; a < n; ++a) {
        if (!((mask >> a) & 1ULL)) continue;
        for (uint64_t d = 1; a + (k - 1) * d < n; ++d) {
            int ok = 1;
            for (uint64_t j = 1; j < k; ++j) {
                if (!((mask >> (a + j * d)) & 1ULL)) {
                    ok = 0;
                    break;
                }
            }
            if (ok) return 1;
        }
    }
    return 0;
}

static uint32_t popcnt64(uint64_t x) {
    uint32_t c = 0;
    while (x) {
        x &= (x - 1);
        ++c;
    }
    return c;
}

static int is_prime_small(uint64_t n) {
    if (n < 2) return 0;
    for (uint64_t d = 2; d * d <= n; ++d) {
        if (n % d == 0) return 0;
    }
    return 1;
}

int main(void) {
    /* 1. Cross-check C11 vs x86-64 NASM ASM on exact r_3(N) and r_4(N) for N = 1..15 */
    uint32_t r3[16] = {0}, r4[16] = {0};
    uint64_t c3[16] = {0}, c4[16] = {0};
    uint64_t asm_ap_mismatches = 0;

    for (uint64_t n = 1; n <= 15; ++n) {
        uint64_t total = 1ULL << n;
        uint32_t best3 = 0, best4 = 0;
        uint64_t cnt3 = 0, cnt4 = 0;
        for (uint64_t mask = 0; mask < total; ++mask) {
            uint64_t h3_asm = has_ap3_mask_asm(n, mask);
            uint64_t h3_c = (uint64_t)has_ap_k_c(3, n, mask);
            if (h3_asm != h3_c) ++asm_ap_mismatches;
            if (!h3_asm) {
                ++cnt3;
                uint32_t pc = popcnt64(mask);
                if (pc > best3) best3 = pc;
            }
            if (!has_ap_k_c(4, n, mask)) {
                ++cnt4;
                uint32_t pc = popcnt64(mask);
                if (pc > best4) best4 = pc;
            }
        }
        r3[n] = best3;
        r4[n] = best4;
        c3[n] = cnt3;
        c4[n] = cnt4;
    }

    /* 2. Cross-check C11 vs x86-64 NASM ASM Chebyshev-Lucas trace law for all odd primes <= 251 */
    uint64_t cheb_pairs = 0;
    uint64_t cheb_law_mismatches = 0;
    uint64_t cheb_asm_mismatches = 0;
    uint64_t cheb_primes = 0;

    for (uint64_t p = 3; p <= 251; p += 2) {
        if (!is_prime_small(p)) continue;
        ++cheb_primes;
        for (uint64_t m = 0; m <= 2 * p + 2; ++m) {
            uint64_t sum_asm = 0;
            uint64_t sum_c = 0;
            for (uint64_t x = 0; x < p; ++x) {
                uint64_t va = cheb_c_mod_asm(p, m, x);
                uint64_t vc = cheb_c_mod_c(p, m, x);
                if (va != vc) ++cheb_asm_mismatches;
                sum_asm = (sum_asm + va) % p;
                sum_c = (sum_c + vc) % p;
            }
            ++cheb_pairs;
            if (sum_asm != predicted_cheb_sum(p, m) || sum_c != predicted_cheb_sum(p, m)) {
                ++cheb_law_mismatches;
            }
        }
    }

    if (asm_ap_mismatches != 0 || cheb_asm_mismatches != 0 || cheb_law_mismatches != 0) {
        fprintf(stderr, "MISMATCH DETECTED!\n");
        return 2;
    }

    printf("{\n");
    printf("  \"engine\": \"iso_c11_x86_64_nasm_asm\",\n");
    printf("  \"r3_1_to_15\": [");
    for (int i = 1; i <= 15; ++i) printf("%u%s", r3[i], i < 15 ? ", " : "");
    printf("],\n");
    printf("  \"r4_1_to_15\": [");
    for (int i = 1; i <= 15; ++i) printf("%u%s", r4[i], i < 15 ? ", " : "");
    printf("],\n");
    printf("  \"count3_1_to_15\": [");
    for (int i = 1; i <= 15; ++i) printf("%llu%s", (unsigned long long)c3[i], i < 15 ? ", " : "");
    printf("],\n");
    printf("  \"count4_1_to_15\": [");
    for (int i = 1; i <= 15; ++i) printf("%llu%s", (unsigned long long)c4[i], i < 15 ? ", " : "");
    printf("],\n");
    printf("  \"asm_ap_mismatches\": %llu,\n", (unsigned long long)asm_ap_mismatches);
    printf("  \"cheb_primes_checked\": %llu,\n", (unsigned long long)cheb_primes);
    printf("  \"cheb_pairs_checked\": %llu,\n", (unsigned long long)cheb_pairs);
    printf("  \"cheb_asm_mismatches\": %llu,\n", (unsigned long long)cheb_asm_mismatches);
    printf("  \"cheb_mismatches\": %llu\n", (unsigned long long)cheb_law_mismatches);
    printf("}\n");
    return 0;
}
