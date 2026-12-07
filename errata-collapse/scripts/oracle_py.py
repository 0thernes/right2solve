#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Pure-Python Reference Oracle (B12) for LTS Errata E4, E5, E6 and Track B
Order-Invariant FO Collapse. Used as the fifth independent oracle and the
target of controlled mutation testing (B13).
"""
from __future__ import annotations

import itertools
import json
import math
from typing import Sequence


def thresh_eq(threshold: int, a: int, b: int) -> bool:
    return min(a, threshold) == min(b, threshold)


def count_p1_zeros(bound: int) -> int:
    return sum(1 for x1 in range(0, bound + 1) if math.gcd(0, abs(x1)) == 1)


def count_p2_zeros(bound: int) -> int:
    cnt = 0
    for x1 in range(0, bound + 1):
        for x2 in range(-bound, bound + 1):
            if x1 == 0 and x2 <= 0:
                continue
            if math.gcd(x1, abs(x2)) == 1:
                cnt += 1
    return cnt


def orient_exact(a: tuple[int, int], b: tuple[int, int], c: tuple[int, int]) -> int:
    cross = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return 1 if cross > 0 else (-1 if cross < 0 else 0)


def on_seg_col(a: tuple[int, int], b: tuple[int, int], p: tuple[int, int]) -> bool:
    return (
        min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
        and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
    )


def seg_intersect(
    a: tuple[int, int], b: tuple[int, int], c: tuple[int, int], d: tuple[int, int]
) -> bool:
    o1 = orient_exact(a, b, c)
    o2 = orient_exact(a, b, d)
    o3 = orient_exact(c, d, a)
    o4 = orient_exact(c, d, b)
    if o1 != o2 and o3 != o4:
        return True
    if o1 == 0 and on_seg_col(a, b, c):
        return True
    if o2 == 0 and on_seg_col(a, b, d):
        return True
    if o3 == 0 and on_seg_col(c, d, a):
        return True
    if o4 == 0 and on_seg_col(c, d, b):
        return True
    return False


def check_polygon(verts: Sequence[tuple[int, int]], buggy_precedence: bool = False) -> bool:
    n = len(verts)
    if n < 3:
        return False
    for i in range(n):
        for j in range(n):
            wrap = (j + (1 % n) != i) if buggy_precedence else ((j + 1) % n != i)
            if i != j and (i + 1) % n != j and wrap:
                if seg_intersect(verts[i], verts[(i + 1) % n], verts[j], verts[(j + 1) % n]):
                    return False
    return True


def eval_phi_lts(m: int, red_mask: int, rank_of: Sequence[int]) -> bool:
    for x in range(m):
        if not ((red_mask >> x) & 1):
            continue
        for y in range(m):
            if rank_of[x] < rank_of[y]:
                return True
    return False


def eval_has_red_and_two(m: int, red_mask: int, rank_of: Sequence[int]) -> bool:
    has_red = any(((red_mask >> x) & 1) == 1 for x in range(m))
    has_pair = any(rank_of[x] < rank_of[y] for x in range(m) for y in range(m))
    return has_red and has_pair


def compute_oracle_report() -> dict[str, object]:
    tri = [(0, 0), (1, 0), (0, 1)]
    sq = [(0, 0), (1, 0), (1, 1), (0, 1)]
    pent = [(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)]

    e6_std_l0 = eval_phi_lts(2, 1, [0, 1])
    e6_rev_l0 = eval_phi_lts(2, 1, [1, 0])
    e6_std_l1 = eval_phi_lts(2, 2, [0, 1])

    thresh = (1 << 2) - 1
    accept: dict[tuple[int, int], bool] = {}
    for n0 in range(thresh + 1):
        for n1 in range(thresh + 1):
            m = n0 + n1
            mask = sum(1 << v for v in range(n0, m))
            accept[(n0, n1)] = eval_has_red_and_two(m, mask, list(range(m)))

    total_checks = 0
    mismatches = 0
    for m in range(6):
        for mask in range(1 << m):
            c1 = bin(mask).count("1")
            c0 = m - c1
            compiled = accept[(min(c0, thresh), min(c1, thresh))]
            for perm in itertools.permutations(range(m)):
                total_checks += 1
                if eval_has_red_and_two(m, mask, perm) != compiled:
                    mismatches += 1

    return {
        "engine": "python_ref",
        "e4_p1_b10": count_p1_zeros(10),
        "e4_p1_b50": count_p1_zeros(50),
        "e4_p2_b10": count_p2_zeros(10),
        "e5_buggy_tri": check_polygon(tri, buggy_precedence=True),
        "e5_buggy_sq": check_polygon(sq, buggy_precedence=True),
        "e5_fixed_tri": check_polygon(tri, buggy_precedence=False),
        "e5_fixed_sq": check_polygon(sq, buggy_precedence=False),
        "e5_fixed_pent": check_polygon(pent, buggy_precedence=False),
        "e6_std_l0": e6_std_l0,
        "e6_rev_l0": e6_rev_l0,
        "e6_std_l1": e6_std_l1,
        "e6_phi_inv": e6_std_l0 == e6_rev_l0,
        "track_b_profiles_total": len(accept),
        "track_b_profiles_accepting": sum(1 for v in accept.values() if v),
        "track_b_exhaustive_checks": total_checks,
        "track_b_mismatches": mismatches,
    }


if __name__ == "__main__":
    print(json.dumps(compute_oracle_report(), indent=2))
