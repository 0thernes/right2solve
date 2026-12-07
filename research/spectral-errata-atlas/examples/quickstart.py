#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Self-contained runnable usage example exercising all six mathematical links."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import lts_oracle as lo  # noqa: E402


def main() -> None:
    print("=== The Spectral Errata Atlas — Quickstart Demo (Links 1-6) ===")
    # Link 1: Hurwitz boundary on C_4 and exact C_5 minor H_7
    r5 = [1, 9, 36, 84, 126, 125, 85, 50, 25]
    print(f"Link 1 (MO-107437) H_Zhang(1, 1, 1) [C_4 unit circle] = {lo.hurwitz_boundary(1, 1, 1)}")
    print(f"Link 1 (MO-107437) C_5 exact Hurwitz minor H_7        = {lo.hurwitz_minor(r5, 7)}")

    # Link 2: Directed Laplacian PSD <=> Eulerian & 5x5 weakly connected kernel
    mat5 = [
        [1, -1, 0, 0, 0],
        [-1, 1, 0, 0, 0],
        [0, 0, 1, -1, 0],
        [0, 0, -1, 1, 0],
        [-1, 0, -1, 0, 2],
    ]
    v1 = [2, 2, 0, 0, 1]
    v2 = [0, 0, 2, 2, 1]
    mv1 = [sum(mat5[i][j] * v1[j] for j in range(5)) for i in range(5)]
    mv2 = [sum(mat5[i][j] * v2[j] for j in range(5)) for i in range(5)]
    print(f"Link 2 (MO-237999) A_mat5 * v1 = {mv1}, A_mat5 * v2 = {mv2} (dim ker >= 2)")

    # Link 3: Exact odd-q symmetric matrix rank-trace bias polynomial G_{q,m}(X)
    for q in (3, 5, 7):
        print(f"Link 3 (MO-298064) G_(F_{q}, m=2) = {lo.odd_q_gen_poly(q, 2)}, G_(F_{q}, m=3) = {lo.odd_q_gen_poly(q, 3)}")

    # Link 4: Exact 1-jet solenoidal orthogonal family check (alpha=2, beta=3, x=1)
    alpha, beta, x = 2, 3, 1
    rho = 1 + alpha * alpha * x * x
    grad_rho = (2 * alpha * alpha * x, 0, 0)
    v_scaled = (0, beta, 0)
    dot_orth = sum(a * b for a, b in zip(grad_rho, v_scaled))
    print(f"Link 4 (MO-331165) rho={rho}, grad_rho={grad_rho}, (rho*v).grad_rho={dot_orth} (orthogonal)")

    # Link 5: Exact Fraction dual refutation vs Bern(1/2)^3
    nondeg = [(0, 0, 0, Fraction(1, 2)), (1, 1, 1, Fraction(1, 3)), (1, 0, 0, Fraction(1, 6))]
    indep = [(i, j, k, Fraction(1, 8)) for i in (0, 1) for j in (0, 1) for k in (0, 1)]
    a5, b5 = lo.compute_mo217457(nondeg)
    d_ref = [a5[n] * b5[n + 1] - b5[n] * a5[n + 1] for n in range(4)]
    dt_ref = [a5[n] * b5[n + 2] - b5[n] * a5[n + 2] for n in range(3)]
    a5i, b5i = lo.compute_mo217457(indep)
    d_ind = [a5i[n] * b5i[n + 1] - b5i[n] * a5i[n + 1] for n in range(5)]
    print(f"Link 5 (MO-217457) 3-atom refutation: D={[str(z) for z in d_ref]}, D~={[str(z) for z in dt_ref]}")
    print(f"Link 5 (MO-217457) Bern(1/2)^3:       D={[str(z) for z in d_ind]} (ratio 7)")

    # Link 6: Unbounded delimited-identifier length spoofing (N=100)
    stream = ["DO", "SD", "DC"] + ["PLAIN"] * 100
    full_res = lo.complete_strip_run(stream)
    spoof_len = lo.prooflen_nodelim_len(stream)
    assert full_res == (103, 0) and spoof_len == 1
    print(f"Link 6 (Lexer Gate) N=100: completeStrip active len={full_res[0]}, noDelim len={spoof_len} (103x spoof!)")


if __name__ == "__main__":
    main()
