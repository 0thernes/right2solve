/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * LLVM libFuzzer harness for integer geometry and number-theoretic kernels (Build Standard B15).
 * Build on Linux with Clang:
 *   clang -O1 -g -fsanitize=fuzzer,address,undefined c/fuzz_errata.c -o c/fuzz_errata
 *   ./c/fuzz_errata -runs=100000
 */

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

static uint64_t gcd_u64_ref(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int64_t orient2d_i64_ref(int64_t ax, int64_t ay, int64_t bx, int64_t by, int64_t cx, int64_t cy) {
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 24) {
        return 0;
    }

    /* Decode bounded coordinates in [-1000000, 1000000] to stay overflow-free in int64. */
    int64_t vals[6];
    for (int i = 0; i < 6; ++i) {
        uint32_t raw = ((uint32_t)data[4 * i])
                     | ((uint32_t)data[4 * i + 1] << 8)
                     | ((uint32_t)data[4 * i + 2] << 16)
                     | ((uint32_t)data[4 * i + 3] << 24);
        vals[i] = (int64_t)(raw % 2000001u) - 1000000;
    }

    /* Invariant 1: 2D orientation is anti-symmetric under swapping B and C. */
    int64_t o_abc = orient2d_i64_ref(vals[0], vals[1], vals[2], vals[3], vals[4], vals[5]);
    int64_t o_acb = orient2d_i64_ref(vals[0], vals[1], vals[4], vals[5], vals[2], vals[3]);
    if (o_abc != -o_acb) {
        abort();
    }

    /* Invariant 2: Cyclic permutation invariance orient(A,B,C) == orient(B,C,A). */
    int64_t o_bca = orient2d_i64_ref(vals[2], vals[3], vals[4], vals[5], vals[0], vals[1]);
    if (o_abc != o_bca) {
        abort();
    }

    /* Invariant 3: GCD commutativity & divisibility on non-negative inputs. */
    uint64_t u = (uint64_t)(vals[0] >= 0 ? vals[0] : -vals[0]);
    uint64_t v = (uint64_t)(vals[1] >= 0 ? vals[1] : -vals[1]);
    uint64_t g1 = gcd_u64_ref(u, v);
    uint64_t g2 = gcd_u64_ref(v, u);
    if (g1 != g2) {
        abort();
    }
    if (g1 != 0 && ((u % g1) != 0 || (v % g1) != 0)) {
        abort();
    }

    return 0;
}
