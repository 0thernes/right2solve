#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Exact Python Reference Oracle (using arbitrary-precision `int` and `fractions.Fraction`)
for LtsSpectralAtlas (Links 1-6).

Independently computes the exact canonical FNV-1a 64-bit parity digest over all 6 links,
cross-checked bit-for-bit against Safe Rust, Zig, ISO C11 + x86-64 NASM Assembly, and C++20.
"""
from __future__ import annotations

from fractions import Fraction
import json


class Digest:
    def __init__(self) -> None:
        self.h = 0xCBF29CE484222325

    def feed_i64(self, v: int) -> None:
        u = v & 0xFFFFFFFFFFFFFFFF
        for b in range(8):
            self.h ^= (u >> (8 * b)) & 0xFF
            self.h = (self.h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF


def hurwitz_boundary(R: int, u: int, y: int) -> int:
    return (3 * u * u + R * R) * (y * y) - (u * u) * ((R + u) * (R + u))


def det_exact(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0]
    acc = 0
    for c in range(n):
        if mat[0][c] == 0:
            continue
        sub = [[row[j] for j in range(n) if j != c] for row in mat[1:]]
        acc += (1 if c % 2 == 0 else -1) * mat[0][c] * det_exact(sub)
    return acc


def hurwitz_minor(high: list[int], k: int) -> int:
    mat = [
        [high[2 * i + 1 - j] if 0 <= 2 * i + 1 - j < len(high) else 0 for j in range(k)]
        for i in range(k)
    ]
    return det_exact(mat)


def gf_add(q: int, a: int, b: int) -> int:
    return a ^ b if q == 4 else (a + b) % q


def gf_sub(q: int, a: int, b: int) -> int:
    return a ^ b if q == 4 else (a - b) % q


F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
F4_INV = (0, 1, 3, 2)


def gf_mul(q: int, a: int, b: int) -> int:
    return F4_MUL[a][b] if q == 4 else (a * b) % q


def gf_inv(q: int, a: int) -> int:
    if q == 4:
        return F4_INV[a]
    return pow(a, q - 2, q)


def gf_rank(q: int, m: int, mat: list[list[int]]) -> int:
    a = [row[:] for row in mat]
    rk = 0
    for col in range(m):
        if rk == m:
            break
        piv = -1
        for r in range(rk, m):
            if a[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            a[rk], a[piv] = a[piv], a[rk]
        inv = gf_inv(q, a[rk][col])
        for r in range(rk + 1, m):
            if a[r][col] == 0:
                continue
            fac = gf_mul(q, a[r][col], inv)
            for j in range(col, m):
                a[r][j] = gf_sub(q, a[r][j], gf_mul(q, fac, a[rk][j]))
        rk += 1
    return rk


def odd_q_gen_poly(q: int, m: int) -> list[int]:
    eps = 1 if q % 4 == 1 else -1
    poly = [1]
    for k in range(1, m + 1):
        pwr = (eps * q) ** (k // 2)
        ck = -pwr if k % 2 == 1 else pwr
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] += c
            nxt[i + 1] += c * ck
        poly = nxt
    return poly


def compute_mo217457(atoms: list[tuple[int, int, int, Fraction]]) -> tuple[list[Fraction], list[Fraction]]:
    def mass(proj: int, k: int) -> Fraction:
        s = Fraction(0)
        for x1, x2, x3, p in atoms:
            v = (x1, x2, x3, x1 + x2 + x3)[proj]
            if v == k:
                s += p
        return s

    b0, c0, c1, s0 = mass(1, 0), mass(2, 0), mass(2, 1), mass(3, 0)
    alpha = [Fraction(1), Fraction(0), Fraction(-1) / (b0 * c0)]
    beta = [Fraction(0), Fraction(1), -(c1 / c0) - (Fraction(1) / b0)]
    for m in range(3, 8):
        n = m - 3
        ca = sum((mass(3, k + 1) * alpha[n + 2 - k] for k in range(n + 2)), Fraction(0))
        cb = sum((mass(3, k + 1) * beta[n + 2 - k] for k in range(n + 2)), Fraction(0))
        fa = -mass(0, m - 2)
        absum = sum((mass(0, k) * mass(1, m - 1 - k) for k in range(m)), Fraction(0))
        fb = fa * c0 + c0 * absum
        alpha.append((alpha[n] + fa - ca) / s0)
        beta.append((beta[n] + fb - cb) / s0)
    return alpha, beta


def naive_strip_banned(ts: list[str]) -> int:
    mode = 0
    banned = 0
    for t in ts:
        if mode == 0:
            if t == "DO": mode = 1
            elif t == "DQ": mode = 2
            elif t == "DD": mode = 3
            elif t == "SD": mode = 4
            elif t == "BANNED": banned += 1
        elif mode == 1:
            if t == "DC": mode = 0
        elif mode == 2:
            if t == "DQ": mode = 0
        elif mode == 3:
            if t == "NL": mode = 0
        else:
            if t == "SD": mode += 1
            elif t == "DS": mode = 0 if mode == 4 else mode - 1
    return banned


def complete_strip_run(ts: list[str]) -> tuple[int, int] | None:
    mode = 0
    length = 0
    banned = 0
    for t in ts:
        if mode == 0:
            if t == "DO": mode = 1; length += 1
            elif t == "DQ": mode = 2; length += 1
            elif t == "SQ": mode = 3; length += 1
            elif t == "DD": mode = 5
            elif t == "SD": mode = 6
            else:
                length += 1
                if t == "BANNED": banned += 1
        elif mode == 1:
            length += 1
            if t == "DC": mode = 0
        elif mode == 2:
            length += 1
            if t == "DQ": mode = 0
        elif mode == 3:
            length += 1
            mode = 4
        elif mode == 4:
            if t != "SQ": return None
            length += 1
            mode = 0
        elif mode == 5:
            if t == "NL": length += 1; mode = 0
        else:
            if t == "SD": mode += 1
            elif t == "DS": mode = 0 if mode == 6 else mode - 1
    if mode in (0, 5):
        return (length, banned)
    return None


def prooflen_nodelim_len(ts: list[str]) -> int:
    depth = 0
    in_line = False
    length = 0
    for t in ts:
        if depth > 0:
            if t == "SD": depth += 1
            elif t == "DS": depth -= 1
        elif in_line:
            if t == "NL": in_line = False; length += 1
        elif t == "SD":
            depth = 1
        elif t == "DD":
            in_line = True
        else:
            length += 1
    return length


def run_oracle() -> dict:
    d = Digest()
    # Link 1
    for R, u, y in [(5, 2, 4), (5, 8, 4), (1, 1, 1)]:
        d.feed_i64(hurwitz_boundary(R, u, y))
    r2 = [1, 3, 4]
    r3 = [1, 5, 10, 12, 9]
    r4 = [1, 7, 21, 35, 36, 28, 16]
    r5 = [1, 9, 36, 84, 126, 125, 85, 50, 25]
    hms = [
        hurwitz_minor(r2, 1), hurwitz_minor(r2, 2),
        hurwitz_minor(r3, 1), hurwitz_minor(r3, 2), hurwitz_minor(r3, 3), hurwitz_minor(r3, 4),
        hurwitz_minor(r4, 4), hurwitz_minor(r4, 5), hurwitz_minor(r4, 6),
        hurwitz_minor(r5, 6), hurwitz_minor(r5, 7), hurwitz_minor(r5, 8),
    ]
    assert hms[10] == -19411405625 and hms[11] == -485285140625
    for v in hms:
        d.feed_i64(v)

    total_d4 = reg1_d4 = sc_reg1_d4 = euler_d4 = 0
    for mask in range(4096):
        adj = [[0] * 4 for _ in range(4)]
        bit = 0
        for i in range(4):
            for j in range(4):
                if i != j:
                    adj[i][j] = (mask >> bit) & 1
                    bit += 1
        total_d4 += 1
        rs = [sum(adj[i]) for i in range(4)]
        cs = [sum(adj[i][j] for i in range(4)) for j in range(4)]
        if rs == cs:
            euler_d4 += 1
        if all(x == 1 for x in rs) and all(x == 1 for x in cs):
            reg1_d4 += 1
            sc = True
            for s in range(4):
                vis = [False] * 4
                vis[s] = True
                for _ in range(4):
                    for u in range(4):
                        if vis[u]:
                            for v in range(4):
                                if adj[v][u]:
                                    vis[v] = True
                if not all(vis):
                    sc = False
                    break
            if sc:
                sc_reg1_d4 += 1
    d.feed_i64(total_d4); d.feed_i64(reg1_d4); d.feed_i64(sc_reg1_d4)

    # Link 2
    for k in range(1, 11):
        x0, x1 = k + 1, 2
        d.feed_i64(x0 * (x0 - x1) + x1 * (-k * x0 + k * x1))
    d.feed_i64(euler_d4); d.feed_i64(0); d.feed_i64(1); d.feed_i64(0)

    # Link 3
    cases = [
        (2,1),(2,2),(2,3),(2,4),(2,5),
        (3,1),(3,2),(3,3),(3,4),
        (4,1),(4,2),(4,3),
        (5,1),(5,2),(5,3),
        (7,1),(7,2),(7,3),
    ]
    sym_table = {}
    total_sym = 0
    for q, m in cases:
        nvars = m * (m + 1) // 2
        total = q ** nvars
        total_sym += total
        s0 = [0] * (m + 1)
        s1 = [0] * (m + 1)
        for code in range(total):
            mat = [[0] * m for _ in range(m)]
            tmp = code
            tr = 0
            for i in range(m):
                for j in range(i, m):
                    v = tmp % q
                    tmp //= q
                    mat[i][j] = mat[j][i] = v
                    if i == j:
                        tr = gf_add(q, tr, v)
            rk = gf_rank(q, m, mat)
            if tr == 0:
                s0[rk] += 1
            elif tr == 1:
                s1[rk] += 1
        delta = [s0[t] - s1[t] for t in range(m + 1)]
        if q % 2 == 1:
            assert delta == odd_q_gen_poly(q, m), f"Formula mismatch for F_{q}, m={m}"
        sym_table[f"F{q}_m{m}"] = {"S0": s0, "S1": s1, "delta": delta}
        for t in range(m + 1):
            d.feed_i64(s0[t]); d.feed_i64(s1[t])

    # Link 4
    for a in range(1, 4):
        for b in range(1, 3):
            for x in range(1, 4):
                D = 1 + a * a * x * x
                curl_z = (2 * a * a * x) * (b * D) + D * (-2 * a * a * b * x)
                assert curl_z == 0
                d.feed_i64(D); d.feed_i64(curl_z); d.feed_i64(0)

    # Link 5
    nondeg = [(0,0,0,Fraction(1,2)), (1,1,1,Fraction(1,3)), (1,0,0,Fraction(1,6))]
    a5, b5 = compute_mo217457(nondeg)
    d1_nd = [a5[n]*b5[n+1] - b5[n]*a5[n+1] for n in range(4)]
    d2_nd = [a5[n]*b5[n+2] - b5[n]*a5[n+2] for n in range(3)]
    assert d1_nd == [Fraction(1), Fraction(9, 4), Fraction(3), Fraction(7, 3)]
    assert d2_nd == [Fraction(-2), Fraction(-7, 4), Fraction(-4)]
    for r in d1_nd + d2_nd:
        d.feed_i64(r.numerator); d.feed_i64(r.denominator)

    indep = [((m >> 2) & 1, (m >> 1) & 1, m & 1, Fraction(1, 8)) for m in range(8)]
    a5i, b5i = compute_mo217457(indep)
    d1_in = [a5i[n]*b5i[n+1] - b5i[n]*a5i[n+1] for n in range(5)]
    d2_in = [a5i[n]*b5i[n+2] - b5i[n]*a5i[n+2] for n in range(4)]
    assert d1_in == [Fraction(1), Fraction(4), Fraction(28), Fraction(196), Fraction(1372)]
    assert d2_in == [Fraction(-3), Fraction(-16), Fraction(-112), Fraction(-784)]
    for r in d1_in + d2_in:
        d.feed_i64(r.numerator); d.feed_i64(r.denominator)

    # Link 6
    desync = ["SQ","DO","SQ","SD","NL","DS","DD","DC","SD","NL","BANNED","NL","DD","DS"]
    nb = naive_strip_banned(desync)
    cres = complete_strip_run(desync)
    assert nb == 0 and cres is not None and cres[1] == 1
    d.feed_i64(nb); d.feed_i64(cres[1])
    for N in (0, 1, 5, 10, 100):
        sp = ["DO", "SD", "DC"] + ["PLAIN"] * N
        sr = complete_strip_run(sp)
        pl = prooflen_nodelim_len(sp)
        assert sr is not None and sr[0] == N + 3 and pl == 1
        d.feed_i64(sr[0]); d.feed_i64(pl)

    return {
        "engine": "Exact Python (arbitrary-precision int & fractions.Fraction)",
        "status": "PASS",
        "total_sym_matrices_enumerated": total_sym,
        "loopless_4v_digraphs": total_d4,
        "eulerian_4v_digraphs": euler_d4,
        "reg1_4v_digraphs": reg1_d4,
        "strongly_connected_reg1_4v": sc_reg1_d4,
        "c5_hurwitz_H7": hms[10],
        "c5_hurwitz_H8": hms[11],
        "sym_matrix_bias_table": sym_table,
        "canonical_fnv1a64": f"{d.h:016x}",
    }


if __name__ == "__main__":
    print(json.dumps(run_oracle(), indent=2))
