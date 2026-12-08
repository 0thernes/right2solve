#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Comprehensive falsifiable, property-based (Hypothesis), negative, and differential test suite
for Wave-7 (`lts-wave7-rigidity-errata`).
"""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
LEAN_DIR = ROOT / "lean"


def test_six_kernels_report_all_pass_zero_classical_choice() -> None:
    report_path = RESULTS / "six_kernels_report.json"
    assert report_path.exists(), "Run scripts/verify_six_kernels.py first"
    rep = json.loads(report_path.read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["static_scan"]["passed"] is True
    assert rep["static_scan"]["hits"] == []
    assert rep["axioms"]["passed"] is True
    assert rep["axioms"]["theorem_count"] == 25
    assert rep["axioms"]["bad_axioms"] == []
    assert set(rep["axioms"]["unique_axioms_used"]).issubset({"propext", "Quot.sound"})
    assert "Classical.choice" not in rep["axioms"]["unique_axioms_used"]
    assert len(rep["kernels"]) == 6
    for kname, kinfo in rep["kernels"].items():
        assert kinfo["passed"] is True, f"Kernel {kname} failed: {kinfo}"
    assert rep["tamper_gate"]["passed"] is True
    assert rep["tamper_gate"]["rejected_with_rc"] != 0


def test_rust_and_python_oracles_agree_bit_for_bit() -> None:
    rust_path = RESULTS / "rust_oracle_report.json"
    py_path = RESULTS / "python_oracle_report.json"
    assert rust_path.exists() and py_path.exists()
    r = json.loads(rust_path.read_text(encoding="utf-8"))
    p = json.loads(py_path.read_text(encoding="utf-8"))
    assert r["all_passed"] is True and p["all_passed"] is True
    assert r["unsafe_code"] == "forbidden"
    assert r["bernstein_fin4_scan"]["total_simplex_points"] == 1_929_500
    assert r["bernstein_fin4_scan"]["spurious_solutions"] == 0
    assert p["bernstein_fin4_scan"]["spurious_solutions"] == 0
    assert r["grothendieck_finite_covers"] == p["grothendieck_finite_covers"]
    assert r["prime_pi_scaled_variance"] == p["prime_pi_scaled_variance"]
    assert r["prime_pi_scaled_variance"]["scaled_var_20"] == 2051
    assert r["prime_pi_scaled_variance"]["scaled_var_50"] == 43116
    assert r["prime_pi_scaled_variance"]["scaled_var_100"] == 490400


@given(
    d=st.integers(min_value=1, max_value=200),
    i=st.integers(min_value=0, max_value=3),
)
@settings(max_examples=200)
def test_property_dirac_always_satisfies_bernstein_equations(d: int, i: int) -> None:
    a = [0, 0, 0, 0]
    a[i] = d
    pa, pb, pc = a[0] + a[1], a[0] + a[2], a[0] + a[3]
    lhs = a[0] * d
    assert lhs == pa * pb == pa * pc == pb * pc


@given(
    a0=st.integers(min_value=1, max_value=50),
    a1=st.integers(min_value=1, max_value=50),
    a2=st.integers(min_value=1, max_value=50),
    a3=st.integers(min_value=1, max_value=50),
)
@settings(max_examples=500)
def test_property_full_support_bernstein_iff_uniform(a0: int, a1: int, a2: int, a3: int) -> None:
    d = a0 + a1 + a2 + a3
    pa, pb, pc = a0 + a1, a0 + a2, a0 + a3
    lhs = a0 * d
    is_bernstein = (lhs == pa * pb) and (lhs == pa * pc) and (lhs == pb * pc)
    is_uniform = (a0 == a1 == a2 == a3)
    assert is_bernstein == is_uniform


@given(
    d=st.integers(min_value=4, max_value=100),
    p=st.integers(min_value=1, max_value=99),
    q=st.integers(min_value=1, max_value=99),
)
@settings(max_examples=400)
def test_property_pair_parity_rigidity(d: int, p: int, q: int) -> None:
    if p >= d or q >= d:
        return
    # Exact integer formulation of P(X=1, X^Y=1) = P(X=1)*P(X^Y=1) for independent X~Ber(p/d), Y~Ber(q/d):
    # p*(d-q)*d == p*(p*(d-q) + (d-p)*q) <=> (d - 2p)*(d - 2q) == 0
    lhs = p * (d - q) * d
    rhs = p * (p * (d - q) + (d - p) * q)
    assert (lhs == rhs) == ((2 * p == d) or (2 * q == d))


def test_zero_llc_hygiene_across_repo() -> None:
    pat = re.compile(r"0thernes\s+LLC", re.IGNORECASE)
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if any(part in {".git", ".lake", "target", "__pycache__"} for part in p.parts):
            continue
        if p.suffix.lower() in {".olean", ".ilean", ".exe", ".dll", ".pdb", ".rlib", ".rmeta"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert not pat.search(txt), f"Forbidden entity string in {p}"
