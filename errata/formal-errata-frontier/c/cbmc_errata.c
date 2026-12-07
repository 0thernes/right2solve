/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * CBMC bounded model checking harness for exact integer geometry and GCD invariants (Build Standard B25).
 * Run with CBMC:
 *   cbmc c/cbmc_errata.c --bounds-check --signed-overflow-check --unsigned-overflow-check --unwind 32
 */

#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER__
int64_t nondet_i64(void);
uint64_t nondet_u64(void);
#else
static int64_t nondet_i64(void) { return 3; }
static uint64_t nondet_u64(void) { return 12; }
#endif

static int64_t orient2d_i64(int64_t ax, int64_t ay, int64_t bx, int64_t by, int64_t cx, int64_t cy) {
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

static uint64_t gcd_u64_bounded(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

int main(void) {
    /* 1. Bounded symbolic check of orient2d_i64 algebraic identities */
    int64_t ax = nondet_i64();
    int64_t ay = nondet_i64();
    int64_t bx = nondet_i64();
    int64_t by = nondet_i64();
    int64_t cx = nondet_i64();
    int64_t cy = nondet_i64();

#ifdef __CPROVER__
    __CPROVER_assume(ax >= -100000 && ax <= 100000);
    __CPROVER_assume(ay >= -100000 && ay <= 100000);
    __CPROVER_assume(bx >= -100000 && bx <= 100000);
    __CPROVER_assume(by >= -100000 && by <= 100000);
    __CPROVER_assume(cx >= -100000 && cx <= 100000);
    __CPROVER_assume(cy >= -100000 && cy <= 100000);
#endif

    int64_t o_abc = orient2d_i64(ax, ay, bx, by, cx, cy);
    int64_t o_acb = orient2d_i64(ax, ay, cx, cy, bx, by);
    int64_t o_bca = orient2d_i64(bx, by, cx, cy, ax, ay);
    assert(o_abc == -o_acb);
    assert(o_abc == o_bca);

    /* 2. Bounded symbolic check of gcd_u64 divisibility and commutativity */
    uint64_t u = nondet_u64();
    uint64_t v = nondet_u64();
#ifdef __CPROVER__
    __CPROVER_assume(u <= 64 && v <= 64);
#endif
    uint64_t g1 = gcd_u64_bounded(u, v);
    uint64_t g2 = gcd_u64_bounded(v, u);
    assert(g1 == g2);
    if (g1 > 0) {
        assert((u % g1) == 0);
        assert((v % g1) == 0);
    }

    /* 3. Concrete punctured-square net double-area = 24 (matches Lean Link 5 witness) */
    int64_t outer_2a = (0 * 0 - 0 * 4) + (4 * 4 - 0 * 4) + (4 * 4 - 4 * 0) + (0 * 0 - 4 * 0);
    int64_t hole_2a = (1 * 1 - 1 * 3) + (3 * 3 - 1 * 3) + (3 * 3 - 3 * 1) + (1 * 1 - 3 * 1);
    assert(outer_2a == 32);
    assert(hole_2a == 8);
    assert(outer_2a - hole_2a == 24);

    return 0;
}
