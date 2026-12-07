#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent exact Python reference oracle (zero floats, exact integers)
for cross-language differential verification of lts-formal-errata-frontier.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path


def exact_totient_table(limit: int) -> tuple[list[int], list[int], list[int]]:
    phi = list(range(limit + 1))
    for i in range(2, limit + 1):
        if phi[i] == i:
            for j in range(i, limit + 1, i):
                phi[j] = (phi[j] // i) * (i - 1)
    tsum = [0] * (limit + 1)
    cgrid = [0] * (limit + 1)
    for m in range(1, limit + 1):
        tsum[m] = tsum[m - 1] + phi[m]
        cgrid[m] = 2 * tsum[m] - 1
    return phi, tsum, cgrid


def exact_manin_check(dirichlet_limit: int = 1000, large_m: int = 100_000) -> dict[str, object]:
    _, tsum, cgrid = exact_totient_table(large_m)
    dirichlet_ok = True
    bounds_ok = True
    for m in range(1, dirichlet_limit + 1):
        if sum(cgrid[m // d] for d in range(1, m + 1)) != m * m:
            dirichlet_ok = False
        p1 = 4 * tsum[m]
        if not (m * m + 4 <= 2 * p1 and p1 <= 2 * m * m + 2):
            bounds_ok = False
    direct_cg_100 = sum(
        1 for a in range(1, 101) for b in range(1, 101) if math.gcd(a, b) == 1
    )
    return {
        "dirichlet_exact_up_to_1000": dirichlet_ok,
        "linear_bounds_exact_up_to_1000": bounds_ok,
        "M_25_p1_count": 4 * tsum[25],
        "M_100_direct_coprime_grid": direct_cg_100,
        "M_100_p1_count": 4 * tsum[100],
        "M_250_p1_count": 4 * tsum[250],
        "M_100000_coprime_grid": cgrid[large_m],
        "M_100000_p1_count": 4 * tsum[large_m],
    }


def exact_fo_check() -> dict[str, object]:
    def eval_lts_phi(col: tuple[int, ...], rank: tuple[int, ...]) -> bool:
        n = len(col)
        return any(col[x] == 1 and rank[x] < rank[y] for x in range(n) for y in range(n))

    flips = eval_lts_phi((1, 0), (0, 1)) and not eval_lts_phi((1, 0), (1, 0))
    checked = 0
    all_ok = True
    for n in range(1, 6):
        for perm in itertools.permutations(range(n)):
            for mask in range(1 << n):
                col = tuple((mask >> i) & 1 for i in range(n))
                diff_ord = any(
                    perm[x] < perm[y] and col[x] != col[y] for x in range(n) for y in range(n)
                )
                diff_pure = (0 in col) and (1 in col)
                if diff_ord != diff_pure:
                    all_ok = False
                checked += 1
    return {
        "lts_phi_flips_on_fin2": flips,
        "models_checked_n1_to_n5": checked,
        "all_match_elimOrder": all_ok,
    }


def exact_finite_topologies(n: int) -> dict[str, object]:
    num_subsets = 1 << n
    full = num_subsets - 1
    interior = num_subsets - 2
    total = t0 = t1 = conn_t1 = 0
    all_t1_discrete = True
    all_open_mask = (1 << num_subsets) - 1
    for bits in range(1 << interior):
        fam = 1 | (1 << full) | (bits << 1)
        opens = [s for s in range(num_subsets) if (fam >> s) & 1]
        if any(
            not ((fam >> (a & b)) & 1 and (fam >> (a | b)) & 1)
            for idx, a in enumerate(opens)
            for b in opens[idx + 1 :]
        ):
            continue
        total += 1
        is_t0 = True
        is_t1 = True
        for x in range(n):
            for y in range(n):
                if x == y:
                    continue
                if not any(((s >> x) & 1) != ((s >> y) & 1) for s in opens):
                    is_t0 = False
                if not any(((s >> x) & 1) and not ((s >> y) & 1) for s in opens):
                    is_t1 = False
        if is_t0:
            t0 += 1
        if is_t1:
            t1 += 1
            if fam != all_open_mask:
                all_t1_discrete = False
            is_conn = not any(
                (fam >> s) & 1 and (fam >> (full ^ s)) & 1 for s in range(1, full)
            )
            if is_conn:
                conn_t1 += 1
    return {
        "total": total,
        "t0": t0,
        "t1": t1,
        "all_t1_discrete": all_t1_discrete,
        "connected_t1": conn_t1,
    }


def exact_holyhedron_and_sic() -> dict[str, object]:
    outer = [(0, 0), (4, 0), (4, 4), (0, 4)]
    hole = [(1, 1), (3, 1), (3, 3), (1, 3)]

    def orient2d(p: tuple[int, int], q: tuple[int, int], r: tuple[int, int]) -> int:
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])

    def area2(poly: list[tuple[int, int]]) -> int:
        return sum(
            poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1]
            for i in range(len(poly))
        )

    net_area2 = area2(outer) - area2(hole)
    interior_ok = all(
        orient2d(outer[i], outer[(i + 1) % 4], hole[j]) > 0
        for i in range(4)
        for j in range(4)
    )
    wrap_ok = all(
        (0 != n - 1 and (0 + 1) % n != n - 1 and (n - 1 + (1 % n)) != 0)
        and not (0 != n - 1 and (0 + 1) % n != n - 1 and ((n - 1 + 1) % n) != 0)
        for n in range(3, 201)
    )

    # Eisenstein Z[omega] Hesse SIC-POVM
    def e_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] + y[0], x[1] + y[1])

    def e_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def e_conj(x: tuple[int, int]) -> tuple[int, int]:
        return (x[0] - x[1], -x[1])

    def e_norm2(x: tuple[int, int]) -> int:
        return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]

    z, o, no, nw, nw2 = (0, 0), (1, 0), (-1, 0), (0, -1), (1, 1)
    hesse = [
        [z, o, no], [z, o, nw], [z, o, nw2],
        [no, z, o], [nw, z, o], [nw2, z, o],
        [o, no, z], [o, nw, z], [o, nw2, z],
    ]
    hesse_ok = True
    for i in range(9):
        for j in range(9):
            acc = z
            for r in range(3):
                acc = e_add(acc, e_mul(e_conj(hesse[i][r]), hesse[j][r]))
            if e_norm2(acc) != (4 if i == j else 1):
                hesse_ok = False
    for r in range(3):
        for s in range(3):
            acc = z
            for i in range(9):
                acc = e_add(acc, e_mul(hesse[i][r], e_conj(hesse[i][s])))
            if acc != ((6, 0) if r == s else z):
                hesse_ok = False

    # Qubit SIC-POVM
    q = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    qubit_ok = all(
        (3 + q[i][0] * q[j][0] + q[i][1] * q[j][1] + q[i][2] * q[j][2]) == (6 if i == j else 2)
        for i in range(4)
        for j in range(4)
    )

    # Cyclotomic n=12 check for x in -15..15
    cyc_ok = all(
        (x - 1) * (x + 1) * (x**2 + x + 1) * (x**2 + 1) * (x**2 - x + 1) * (x**4 - x**2 + 1)
        == x**12 - 1
        for x in range(-15, 16)
    )

    return {
        "punctured_square_net_area2": net_area2,
        "punctured_square_interior_ok": interior_ok,
        "buggy_wraparound_all_3_to_200": wrap_ok,
        "qubit_sic_exact": qubit_ok,
        "hesse_qutrit_sic_exact": hesse_ok,
        "cyclotomic_n12_exact_m15_to_15": cyc_ok,
    }


def run_oracle() -> dict[str, object]:
    return {
        "engine": "python-exact-naive-oracle",
        "order_invariant_fo": exact_fo_check(),
        "manin": exact_manin_check(),
        "finite_topologies": {
            f"n{n}": exact_finite_topologies(n) for n in (1, 2, 3, 4)
        },
        "holyhedron_and_sic": exact_holyhedron_and_sic(),
    }


if __name__ == "__main__":
    print(json.dumps(run_oracle(), indent=2))
