/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * C11 test harness for hand-written x86-64 Microsoft x64 ABI assembly kernels.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

extern int64_t asm_hypergeom_diff(int64_t N, int64_t i, int64_t j);
extern int64_t asm_zsqrt2_norm_sq(int64_t a, int64_t b);
extern uint64_t asm_lexer_desync_check(const uint8_t *buf, uint64_t len);

int main(void) {
    int fails = 0;
    uint64_t checked_triples = 0;

    /* 1. Exhaustive Link 4 factorization identity check across N <= 40, i <= 200 */
    for (int64_t N = 0; N <= 40; ++N) {
        for (int64_t i = 2 * N + 2; i <= 200; ++i) {
            for (int64_t j = N; j < i; ++j) {
                int64_t lhs = asm_hypergeom_diff(N, i, j);
                int64_t rhs = (i + 1) * (2 * i + 2 * N - 1 - 4 * j);
                if (lhs != rhs) fails++;
                checked_triples++;
            }
        }
    }

    /* 2. Link 3 Z[sqrt(2)] Pell-unit norm check: N((1+sqrt(2))^k) = (-1)^k for k = 0..20 */
    int64_t a = 1, b = 0;
    int pell_ok = 1;
    for (int k = 0; k <= 20; ++k) {
        int64_t expected = (k % 2 == 0) ? 1 : -1;
        if (asm_zsqrt2_norm_sq(a, b) != expected) {
            pell_ok = 0;
            fails++;
        }
        int64_t na = a + 2 * b;
        int64_t nb = a + b;
        a = na;
        b = nb;
    }

    /* 3. Link 5 charQuoteWitness: other, squote, dquote, squote, other, dash, dash, other */
    const uint8_t witness[8] = {0, 2, 1, 2, 0, 4, 4, 0};
    uint64_t mask = asm_lexer_desync_check(witness, 8);
    /* Expect: buggy.inStr=1 (bit0), buggy.inComment=0 (bit1), patched.inStr=0 (bit2), patched.inComment=1 (bit3) => 0b1001 = 9 */
    int lexer_ok = (mask == 9ULL);
    if (!lexer_ok) fails++;

    printf("{\"engine\":\"x86_64_asm\",\"hypergeom_triples_checked\":%" PRIu64
           ",\"pell_units_checked\":21,\"pell_ok\":%s,\"lexer_mask\":%" PRIu64
           ",\"lexer_ok\":%s,\"all_passed\":%s}\n",
           checked_triples,
           pell_ok ? "true" : "false",
           mask,
           lexer_ok ? "true" : "false",
           (fails == 0) ? "true" : "false");
    return (fails == 0) ? 0 : 1;
}
