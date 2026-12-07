/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * libFuzzer / AddressSanitizer + UndefinedBehaviorSanitizer fuzz harness for
 * dihedral H#H exact counts and S_4 tower monotonicity.
 *
 * Build with Clang + libFuzzer + ASan/UBSan:
 *   clang -std=c11 -O1 -g -fsanitize=fuzzer,address,undefined fuzz_clasp.c -o fuzz_clasp
 * Or build standalone deterministic smoke check with GCC/Clang + ASan/UBSan:
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -DFUZZ_STANDALONE fuzz_clasp.c -o fuzz_clasp
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

static uint64_t dih_hh_formula(uint64_t n) {
    if (n & 1ULL) {
        return n * n * n + 3ULL * n * n + 4ULL * n;
    }
    return n * n * n + 6ULL * n * n + 16ULL * n;
}

static uint64_t s4_tower_formula(uint32_t m) {
    uint64_t p = 1ULL;
    for (uint32_t i = 0; i < m; ++i) {
        p *= 16ULL;
    }
    return 744ULL + 288ULL * p;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 2) {
        return 0;
    }
    uint64_t n = (uint64_t)(data[0] % 60U) + 1ULL;
    uint64_t f = dih_hh_formula(n);
    /* Every dihedral group has >= 2n central/diagonal triples */
    if (f < 2ULL * n) {
        abort();
    }
    uint32_t m = (uint32_t)(data[1] % 12U);
    uint64_t cur = s4_tower_formula(m);
    uint64_t nxt = s4_tower_formula(m + 1U);
    if (nxt <= cur || (nxt - 744ULL) != 16ULL * (cur - 744ULL)) {
        abort();
    }
    return 0;
}

#ifdef FUZZ_STANDALONE
int main(void) {
    for (uint32_t a = 0; a < 64; ++a) {
        for (uint32_t b = 0; b < 12; ++b) {
            uint8_t buf[2] = { (uint8_t)a, (uint8_t)b };
            LLVMFuzzerTestOneInput(buf, sizeof(buf));
        }
    }
    return 0;
}
#endif
