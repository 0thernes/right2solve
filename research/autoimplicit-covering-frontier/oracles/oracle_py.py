#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact Python Reference Oracle for `autoimplicit-covering-frontier`.

Computes three independent mathematical workloads and emits a deterministic FNV-1a64
digest cross-checked bit-for-bit against Safe Rust, Zig, ISO C11, C++20, and x86-64 NASM ASM:
  1. Erdos #689 bare + P3/P4/P5 CRT cyclic-window upper bounds for all 1 <= n <= 500
     plus exact P6 (M=30,030) period constants and impossibility ceilings.
  2. Erdos #222 exact sum-of-two-squares sieve & record gaps up to N = 100,000 plus
     exhaustive verification of Bambah-Chowla (M - N - 1)^4 <= 64 * N on [0, 100,000].
  3. Exact 64-coordinate Strassen <2,2,2> and 729-coordinate Laderman <3,3,3> bilinear
     tensor verification over Z.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

FNV_OFFSET = 14695981039346656037
FNV_PRIME = 1099511628211
MASK64 = (1 << 64) - 1


def fnv_u64(h: int, v: int) -> int:
    v &= MASK64
    for shift in range(0, 64, 8):
        h ^= (v >> shift) & 0xFF
        h = (h * FNV_PRIME) & MASK64
    return h


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def build_weight_table(ps: list[int], M: int) -> list[int]:
    w = [0] * M
    for u in range(M):
        c = 0
        for p in ps:
            if u % p == 0:
                c += 1
        w[u] = 2 if c >= 2 else c
    return w


def sliding_max_window(w: list[int], M: int, r: int) -> int:
    if r == 0:
        return 0
    cur = sum(w[i % M] for i in range(r))
    best = cur
    for u in range(1, M):
        cur = cur - w[u - 1] + w[(u + r - 1) % M]
        if cur > best:
            best = cur
    return best


STRASSEN_U = [
    [(0, 1), (3, 1)],
    [(2, 1), (3, 1)],
    [(0, 1)],
    [(3, 1)],
    [(0, 1), (1, 1)],
    [(2, 1), (0, -1)],
    [(1, 1), (3, -1)],
]
STRASSEN_V = [
    [(0, 1), (3, 1)],
    [(0, 1)],
    [(1, 1), (3, -1)],
    [(2, 1), (0, -1)],
    [(3, 1)],
    [(0, 1), (1, 1)],
    [(2, 1), (3, 1)],
]
STRASSEN_W = [
    [(0, 1), (3, 1), (4, -1), (6, 1)],
    [(2, 1), (4, 1)],
    [(1, 1), (3, 1)],
    [(0, 1), (1, -1), (2, 1), (5, 1)],
]

LADERMAN_U = [
    [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (7, -1), (8, -1)],
    [(0, 1), (3, -1)],
    [(4, 1)],
    [(0, -1), (3, 1), (4, 1)],
    [(3, 1), (4, 1)],
    [(0, 1)],
    [(0, -1), (6, 1), (7, 1)],
    [(0, -1), (6, 1)],
    [(6, 1), (7, 1)],
    [(0, 1), (1, 1), (2, 1), (4, -1), (5, -1), (6, -1), (7, -1)],
    [(7, 1)],
    [(2, -1), (7, 1), (8, 1)],
    [(2, 1), (8, -1)],
    [(2, 1)],
    [(7, 1), (8, 1)],
    [(2, -1), (4, 1), (5, 1)],
    [(2, 1), (5, -1)],
    [(4, 1), (5, 1)],
    [(1, 1)],
    [(5, 1)],
    [(3, 1)],
    [(6, 1)],
    [(8, 1)],
]
LADERMAN_V = [
    [(4, 1)],
    [(1, -1), (4, 1)],
    [(0, -1), (1, 1), (3, 1), (4, -1), (5, -1), (6, -1), (8, 1)],
    [(0, 1), (1, -1), (4, 1)],
    [(0, -1), (1, 1)],
    [(0, 1)],
    [(0, 1), (2, -1), (5, 1)],
    [(2, 1), (5, -1)],
    [(0, -1), (2, 1)],
    [(5, 1)],
    [(0, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, -1), (7, 1)],
    [(4, 1), (6, 1), (7, -1)],
    [(4, 1), (7, -1)],
    [(6, 1)],
    [(6, -1), (7, 1)],
    [(5, 1), (6, 1), (8, -1)],
    [(5, 1), (8, -1)],
    [(6, -1), (8, 1)],
    [(3, 1)],
    [(7, 1)],
    [(2, 1)],
    [(1, 1)],
    [(8, 1)],
]
LADERMAN_W = [
    [(5, 1), (13, 1), (18, 1)],
    [(0, 1), (3, 1), (4, 1), (5, 1), (11, 1), (13, 1), (14, 1)],
    [(5, 1), (6, 1), (8, 1), (9, 1), (13, 1), (15, 1), (17, 1)],
    [(1, 1), (2, 1), (3, 1), (5, 1), (13, 1), (15, 1), (16, 1)],
    [(1, 1), (3, 1), (4, 1), (5, 1), (19, 1)],
    [(13, 1), (15, 1), (16, 1), (17, 1), (20, 1)],
    [(5, 1), (6, 1), (7, 1), (10, 1), (11, 1), (12, 1), (13, 1)],
    [(11, 1), (12, 1), (13, 1), (14, 1), (21, 1)],
    [(5, 1), (6, 1), (7, 1), (8, 1), (22, 1)],
]


def to_dense(sparse: list[list[tuple[int, int]]], cols: int) -> list[list[int]]:
    out = []
    for row in sparse:
        r = [0] * cols
        for idx, val in row:
            r[idx] = val
        out.append(r)
    return out


def run_oracle() -> dict:
    h = FNV_OFFSET

    # Workload A: Erdos #689 bare + P3/P4/P5/P6 over 1 <= n <= 500
    primes = [p for p in range(2, 501) if is_prime(p)]
    w3 = build_weight_table([2, 3, 5], 30)
    w4 = build_weight_table([2, 3, 5, 7], 210)
    w5 = build_weight_table([2, 3, 5, 7, 11], 2310)
    w6 = build_weight_table([2, 3, 5, 7, 11, 13], 30030)

    E3, E4, E5, E6 = sum(w3), sum(w4), sum(w5), sum(w6)
    W3 = sum(30 // p for p in [2, 3, 5]) - E3
    W4 = sum(210 // p for p in [2, 3, 5, 7]) - E4
    W5 = sum(2310 // p for p in [2, 3, 5, 7, 11]) - E5
    W6 = sum(30030 // p for p in [2, 3, 5, 7, 11, 13]) - E6

    for v in (E3, W3, E4, W4, E5, W5, E6, W6):
        h = fnv_u64(h, v)

    max_bare_uncond = 0
    max_p3_uncond = 0
    max_p4_fail = 0
    max_p5_uncond = 0
    max_p6_uncond = 0
    max_p6_fail = 0
    bare_broken = False
    p3_broken = False
    p5_broken = False
    p6_broken = False

    series_rows = []
    for n in range(1, 501):
        ps_le = [p for p in primes if p <= n]
        bare = sum((n + p - 1) // p for p in ps_le)
        if not bare_broken:
            if bare < 2 * n:
                max_bare_uncond = n
            else:
                bare_broken = True

        if n >= 5:
            q3, r3 = divmod(n, 30)
            rem3 = sum((n + p - 1) // p for p in ps_le if p > 5)
            ub3 = q3 * E3 + sliding_max_window(w3, 30, r3) + rem3
        else:
            ub3 = bare
        if not p3_broken:
            if ub3 < 2 * n:
                max_p3_uncond = n
            else:
                p3_broken = True

        if n >= 7:
            q4, r4 = divmod(n, 210)
            rem4 = sum((n + p - 1) // p for p in ps_le if p > 7)
            ub4 = q4 * E4 + sliding_max_window(w4, 210, r4) + rem4
        else:
            ub4 = bare
        if ub4 < 2 * n:
            max_p4_fail = n

        if n >= 11:
            q5, r5 = divmod(n, 2310)
            rem5 = sum((n + p - 1) // p for p in ps_le if p > 11)
            ub5 = q5 * E5 + sliding_max_window(w5, 2310, r5) + rem5
        else:
            ub5 = bare
        if not p5_broken:
            if ub5 < 2 * n:
                max_p5_uncond = n
            else:
                p5_broken = True

        h = fnv_u64(h, n)
        h = fnv_u64(h, bare)
        h = fnv_u64(h, ub3)
        h = fnv_u64(h, ub4)
        h = fnv_u64(h, ub5)

        if n <= 320:
            if n >= 13:
                rem6 = sum((n + p - 1) // p for p in ps_le if p > 13)
                ub6 = sliding_max_window(w6, 30030, n) + rem6
            else:
                ub6 = bare
            if not p6_broken:
                if ub6 < 2 * n:
                    max_p6_uncond = n
                else:
                    p6_broken = True
            if ub6 < 2 * n:
                max_p6_fail = n
            h = fnv_u64(h, ub6)
        else:
            ub6 = -1

        series_rows.append({"n": n, "bare": bare, "ub3": ub3, "ub4": ub4, "ub5": ub5, "ub6": ub6})

    # Workload B: Erdos #222 sums of two squares up to 100,000 + Bambah-Chowla verification
    NMAX = 100000
    is_s2 = bytearray(NMAX + 1)
    lim = math.isqrt(NMAX)
    for x in range(lim + 1):
        x2 = x * x
        for y in range(x, lim + 1):
            s = x2 + y * y
            if s > NMAX:
                break
            is_s2[s] = 1
    s2_count = sum(is_s2)
    prev = 0
    max_gap = 0
    records = []
    for n in range(1, NMAX + 1):
        if is_s2[n]:
            g = n - prev
            if g > max_gap:
                max_gap = g
                records.append([prev, n, g])
            prev = n
    bc_ok = 1
    for N in range(NMAX + 1):
        x = math.isqrt(N)
        y = math.isqrt(N - x * x) + 1
        M = x * x + y * y
        d = M - N - 1
        if not (M > N and d * d * d * d <= 64 * N):
            bc_ok = 0
            break
    h = fnv_u64(h, s2_count)
    h = fnv_u64(h, len(records))
    h = fnv_u64(h, bc_ok)
    for a, b, g in records:
        h = fnv_u64(h, a)
        h = fnv_u64(h, b)
        h = fnv_u64(h, g)

    # Workload C: Strassen 7 (64 coords) & Laderman 23 (729 coords) exact bilinear tensor check
    su = to_dense(STRASSEN_U, 4)
    sv = to_dense(STRASSEN_V, 4)
    sw = to_dense(STRASSEN_W, 7)
    strassen_mismatches = 0
    for e in range(4):
        r, c = divmod(e, 2)
        for i in range(4):
            ia, ka = divmod(i, 2)
            for j in range(4):
                kb, jb = divmod(j, 2)
                expected = 1 if (ia == r and jb == c and ka == kb) else 0
                got = sum(sw[e][m] * su[m][i] * sv[m][j] for m in range(7))
                if got != expected:
                    strassen_mismatches += 1
                h = fnv_u64(h, got & MASK64)

    lu = to_dense(LADERMAN_U, 9)
    lv = to_dense(LADERMAN_V, 9)
    lw = to_dense(LADERMAN_W, 23)
    laderman_mismatches = 0
    for e in range(9):
        r, c = divmod(e, 3)
        for i in range(9):
            ia, ka = divmod(i, 3)
            for j in range(9):
                kb, jb = divmod(j, 3)
                expected = 1 if (ia == r and jb == c and ka == kb) else 0
                got = sum(lw[e][m] * lu[m][i] * lv[m][j] for m in range(23))
                if got != expected:
                    laderman_mismatches += 1
                h = fnv_u64(h, got & MASK64)

    h = fnv_u64(h, strassen_mismatches)
    h = fnv_u64(h, laderman_mismatches)

    return {
        "engine": "python",
        "digest_fnv1a64": f"{h:016x}",
        "erdos689": {
            "E3": E3, "W3": W3,
            "E4": E4, "W4": W4,
            "E5": E5, "W5": W5,
            "E6": E6, "W6": W6,
            "max_bare_uncond": max_bare_uncond,
            "max_p3_uncond": max_p3_uncond,
            "max_p4_fail": max_p4_fail,
            "max_p5_uncond": max_p5_uncond,
            "max_p6_uncond": max_p6_uncond,
            "max_p6_fail": max_p6_fail,
        },
        "erdos222": {
            "nmax": NMAX,
            "s2_count": s2_count,
            "record_count": len(records),
            "records": records,
            "bambah_chowla_all_pass": bool(bc_ok),
        },
        "bilinear": {
            "strassen_coords": 64,
            "strassen_mismatches": strassen_mismatches,
            "laderman_coords": 729,
            "laderman_mismatches": laderman_mismatches,
        },
        "series": series_rows,
    }


def main() -> None:
    res = run_oracle()
    if "--save-series" in sys.argv:
        out_dir = Path(__file__).resolve().parent.parent / "results"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "erdos689_series.json").write_bytes(
            (json.dumps(res, indent=2) + "\n").encode("utf-8")
        )
    summary = {k: v for k, v in res.items() if k != "series"}
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
