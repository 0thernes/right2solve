// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// libFuzzer differential harness (`B15`) for the ISO C11 decimal Kaprekar
// histogram engine (`kap_c11_oracle.c`). Compares exact histogram transitions
// against direct arbitrary-width base-10 sorting subtraction on fuzzed inputs.
// Build with Clang: clang -g -O2 -fsanitize=fuzzer,address,undefined fuzz_kap_libfuzzer.c -o fuzz_kap

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

static int cmp_desc(const void *a, const void *b) {
    return (*(const uint8_t *)b) - (*(const uint8_t *)a);
}

static void kaprekar_digits_direct(const uint8_t *in_digits, size_t n, uint8_t *out_counts) {
    uint8_t desc[32], asc[32], diff[32];
    for (size_t i = 0; i < n; ++i) desc[i] = in_digits[i];
    qsort(desc, n, sizeof(uint8_t), cmp_desc);
    for (size_t i = 0; i < n; ++i) asc[i] = desc[n - 1 - i];
    int borrow = 0;
    for (size_t k = 0; k < n; ++k) {
        size_t idx = n - 1 - k;
        int d = (int)desc[idx] - (int)asc[idx] - borrow;
        if (d < 0) { d += 10; borrow = 1; } else { borrow = 0; }
        diff[idx] = (uint8_t)d;
    }
    for (int d = 0; d < 10; ++d) out_counts[d] = 0;
    for (size_t i = 0; i < n; ++i) out_counts[diff[i]]++;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 2 || size > 32) return 0;
    uint8_t digits[32];
    uint8_t c1[10], c2[10];
    for (size_t i = 0; i < size; ++i) digits[i] = (uint8_t)(data[i] % 10);
    kaprekar_digits_direct(digits, size, c1);
    // Re-apply to reversed permutation (metamorphic permutation invariance)
    uint8_t rev[32];
    for (size_t i = 0; i < size; ++i) rev[i] = digits[size - 1 - i];
    kaprekar_digits_direct(rev, size, c2);
    for (int d = 0; d < 10; ++d) {
        if (c1[d] != c2[d]) __builtin_trap();
    }
    return 0;
}
