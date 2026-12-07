# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Differential, Property, Forensic, and Negative Test Suite for lts-forensic-soundness-frontier.

Cross-checks ALL 7 independent engines (Lean 4.35.0 6-kernel report, Safe Rust,
Zig, ISO C11 + x86-64 NASM Assembly + 6/6 mutation report, C++20 homogeneous
Lyapunov & Fiedler spectral oracle, native Eshkol, Classical quantum_rng
companion) plus exact forensic audit JSON invariants.
"""

from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
FORENSIC = ROOT / "data" / "forensic_audit"


def kap_step_py(h: tuple[int, ...]) -> tuple[int, ...] | None:
    w = sum(h)
    m, p = w // 2, w % 2
    L = [sum(h[:k]) for k in range(11)]
    U = [sum(h[10 - k :]) for k in range(11)]
    C = [0] + [max(min(m, U[10 - d - y], L[y + 1]) for y in range(10 - d)) for d in range(1, 10)]
    c = [m - C[1]] + [C[d] - C[d + 1] for d in range(1, 9)] + [C[9]]
    nz = [d for d in range(1, 10) if c[d] > 0]
    if not nz:
        return None
    r, s = nz[0], nz[-1]
    if r == 1 and s == 1 and c[1] == 1:
        return None
    adj = [0] * 10
    adj[10 - s] += 1
    adj[9 - s] -= 1
    adj[r - 1] += 1
    adj[r] -= 1
    base = [
        c[9],
        c[1] + c[8],
        c[2] + c[7],
        c[3] + c[6],
        c[4] + c[5],
        c[4] + c[5],
        c[3] + c[6],
        c[2] + c[7],
        c[1] + c[8],
        c[9] + 2 * c[0] + p,
    ]
    return tuple(base[i] + adj[i] for i in range(10))


def kap_int_py(x: int, width: int) -> tuple[int, ...]:
    s = str(x).zfill(width)
    asc = int("".join(sorted(s)))
    desc = int("".join(sorted(s, reverse=True)))
    out = str(desc - asc).zfill(width)
    return tuple(out.count(str(d)) for d in range(10))


def hist_of_py(x: int, width: int) -> tuple[int, ...]:
    s = str(x).zfill(width)
    return tuple(s.count(str(d)) for d in range(10))


def test_six_lean_kernels_all_passed_and_zero_classical_choice() -> None:
    rep = json.loads((RESULTS / "six_kernels_report.json").read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["stats"]["kernels_passed"] == 6
    assert rep["stats"]["kernels_total"] == 6
    for kname, kdata in rep["kernels"].items():
        assert kdata["pass"] is True, f"Kernel {kname} failed"
    ax = rep["gates"]["verify_axioms"]
    assert ax["pass"] is True
    assert ax["classical_choice_used"] is False
    assert ax["banned_hits"] == []
    assert ax["unknown_axioms"] == []
    assert ax["audited_theorems"] >= 68
    assert rep["gates"]["palomar_signature_match"]["pass"] is True
    assert rep["gates"]["challenge_signature_match"]["pass"] is True
    assert rep["gates"]["live_negative_tamper"]["pass"] is True
    assert rep["gates"]["lean_hygiene"]["pass"] is True
    assert rep["gates"]["lean_hygiene"]["max_lines_per_file"] < 10000


def test_all_six_polyglot_oracles_passed_and_agree() -> None:
    poly = json.loads((RESULTS / "polyglot_summary.json").read_text(encoding="utf-8"))
    assert poly["all_passed"] is True
    for name, info in poly["oracles"].items():
        assert info["pass"] is True, f"Oracle {name} failed"

    rust = json.loads((RESULTS / "rust_oracle.json").read_text(encoding="utf-8"))
    zig = json.loads((RESULTS / "zig_oracle.json").read_text(encoding="utf-8"))
    casm = json.loads((RESULTS / "c_asm_oracle.json").read_text(encoding="utf-8"))
    mut = json.loads((RESULTS / "mutation_report.json").read_text(encoding="utf-8"))
    cpp = json.loads((RESULTS / "cpp20_oracle.json").read_text(encoding="utf-8"))
    esk = json.loads((RESULTS / "eshkol_oracle.json").read_text(encoding="utf-8"))
    tp = json.loads((RESULTS / "third_party_companion.json").read_text(encoding="utf-8"))

    # Cross-engine agreement on Mo474314 exact invariants
    assert rust["mo474314"]["kappa_graphR"] == zig["mo474314"]["kappa_graphR"] == 7
    assert rust["mo474314"]["kappa_graphG"] == zig["mo474314"]["kappa_graphG"] == 3
    assert rust["mo474314"]["edges_graphR"] == zig["mo474314"]["edges_graphR"] == 84
    assert rust["mo474314"]["edges_graphG"] == zig["mo474314"]["edges_graphG"] == 177
    assert rust["mo474314"]["graphR_3_colorable"] is False
    assert rust["mo474314"]["graphR_4_colorable"] is True
    assert rust["mo474314"]["graphG_has_K6"] is True
    assert casm["mo474314_cut3_separates"] is True
    assert cpp["fiedler_lambda2_graphR"] > 2.5
    assert cpp["fiedler_lambda2_graphG"] < 0.35
    assert cpp["fiedler_collapse_ratio"] > 7.5

    # Cross-engine agreement on Kaprekar OEIS A164735 / A164736 / 7-cycles / homogeneous dichotomy
    assert rust["a164735_exact_match"] is True and zig["a164735_exact_match"] is True
    assert rust["a164736_exact_match"] is True and zig["a164736_exact_match"] is True
    assert rust["seven_cycles_exact_match"] is True and zig["seven_cycles_exact_match"] is True
    assert rust["six_cycles_all_zero"] is True and zig["six_cycles_all_zero"] is True
    assert rust["differential_mismatches"] == 0
    assert casm["asm_vs_c11_ref_mismatches"] == 0
    assert casm["asm_vs_direct_int_mismatches"] == 0
    assert mut["all_killed"] is True and mut["mutants_killed"] == 6
    assert cpp["mass_violations"] == 0
    assert cpp["lyapunov1_u_violations"] == 0
    assert cpp["lyapunov2_min_v1_2u_violations"] == 0
    assert cpp["period_ge4_in_cone_found"] == 0
    assert esk["all_passed"] is True and esk["metrics"]["ESHKOL_FIVE_CYCLE_PASS"] == 54
    assert tp["all_passed"] is True and tp["mismatches"] == 0


def test_python_property_kaprekar_operator_vs_direct_int() -> None:
    rng = random.Random(20261206)
    for width in range(2, 22):
        hi = 10**width - 1
        for _ in range(300):
            x = rng.randint(0, hi)
            h = hist_of_py(x, width)
            direct = kap_int_py(x, width)
            got = kap_step_py(h)
            if got is None:
                assert direct[0] == width or (direct[0] == 1 and direct[9] == width - 1)
            else:
                assert got == direct


def test_oeis_a164736_order9_recurrence_and_six_families() -> None:
    rust = json.loads((RESULTS / "rust_oracle.json").read_text(encoding="utf-8"))
    seq = [0] + rust["a164736_counts_1_to_35"]
    assert seq[1:26] == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 5, 0, 6, 0, 6, 1, 6, 3, 6, 5, 6]
    for n in range(16, 36):
        pred = (
            seq[n - 1] + seq[n - 2] - 2 * seq[n - 3]
            + seq[n - 4] + seq[n - 5] - 2 * seq[n - 6]
            + seq[n - 7] + seq[n - 8] - seq[n - 9]
        )
        assert seq[n] == pred, f"Order-9 recurrence mismatch at n={n}"


def test_oeis_a164735_kauers_koutschan_order23_recurrence() -> None:
    rust = json.loads((RESULTS / "rust_oracle.json").read_text(encoding="utf-8"))
    seq = [0] + rust["a164735_counts_1_to_35"]
    assert seq[1:26] == [0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 10, 0, 20, 0, 36, 0, 60, 1, 94, 4, 141, 10, 204, 21]
    # Exact degree-23 denominator (1-x^9)(1-x^6)(1-x^2)^4
    d3 = [
        (0, 1), (2, -4), (4, 6), (6, -5), (8, 5), (9, -1), (10, -6), (11, 4),
        (12, 4), (13, -6), (14, -1), (15, 5), (17, -5), (19, 6), (21, -4), (23, 1),
    ]
    for n in range(26, 36):
        s = sum(coeff * seq[n - lag] for lag, coeff in d3)
        assert s == 0, f"Order-23 recurrence mismatch at n={n}: got {s}"


def test_forensic_three_site_audit_pinned_counts() -> None:
    import gzip
    import hashlib

    summary = json.loads((FORENSIC / "forensic_summary.json").read_text(encoding="utf-8"))
    wc = summary["wiki_reuse_census"]
    assert wc["total_candidates"] == 1036
    assert wc["truncation_collisions_total"] == 353
    assert wc["namespace_capture_collisions_proven"] == 43
    assert wc["combined_proven_false_positives"] == 396
    assert wc["headline_openNeeded_0_total"] == 22
    assert wc["headline_openNeeded_0_false_positives"] == 18

    rev = summary["oma_open_review_counts"]
    assert rev["total_reviewed"] == 9835
    assert rev["confirmed"] == 3099
    assert rev["flagged"] == 2167
    assert rev["known"] == 4569
    assert rev["non_confirmed_count"] == 6736

    # Verify SHA-256 integrity of every archived forensic snapshot (transparently decompressing .json.gz)
    for fname, meta in summary["archived_files"].items():
        p = FORENSIC / fname
        gz_p = p.with_suffix(p.suffix + ".gz")
        assert p.exists() or gz_p.exists(), f"Missing archived snapshot: {fname}"
        data = p.read_bytes() if p.exists() else gzip.decompress(gz_p.read_bytes())
        assert len(data) == meta["bytes"]
        assert hashlib.sha256(data).hexdigest() == meta["sha256"]


def test_negative_non_cycle_rejection() -> None:
    # Perturbing 11-digit 5-cycle seed breaks period 5
    bad = (0, 1, 1, 1, 3, 2, 1, 1, 1, 1)
    cur = bad
    for _ in range(5):
        cur = kap_step_py(cur)
        assert cur is not None
    assert cur != bad


def test_qgtl_and_moonlab_classical_companions_passed() -> None:
    qgtl = json.loads((RESULTS / "qgtl_companion.json").read_text(encoding="utf-8"))
    moon = json.loads((RESULTS / "moonlab_companion.json").read_text(encoding="utf-8"))
    assert qgtl["all_passed"] is True
    assert qgtl["regular_cone_orbit_order3"] is True
    assert qgtl["equilateral_isometry_ok"] is True
    assert moon["all_passed"] is True
    assert moon["uniform_max_err"] < 1e-12
    assert moon["ghz_p000"] == 0.5 and moon["ghz_p111"] == 0.5
