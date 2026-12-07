#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive pytest suite: falsifiable, negative-control, property, and differential checks."""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

from hypothesis import given, settings, strategies as st

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "reference"))

import oracle  # noqa: E402


def test_c4_eigenvector_and_cycle_phase_transition() -> None:
    assert oracle.verify_c4_eigenvector()
    assert oracle.cycle_min_nontrivial_real_part(2) > 1.0
    assert oracle.cycle_min_nontrivial_real_part(3) > 0.0
    assert abs(oracle.cycle_min_nontrivial_real_part(4)) < 1e-12
    for n in range(5, 25):
        assert oracle.cycle_min_nontrivial_real_part(n) < 0.0


def test_mo298064_exact_trace_rank_inversions() -> None:
    assert oracle.count_sym2_mod(2, 1, 0) == 1
    assert oracle.count_sym2_mod(2, 1, 1) == 2
    assert oracle.count_sym3_mod(2, 3, 0) == 12
    assert oracle.count_sym3_mod(2, 3, 1) == 16
    assert oracle.count_sym3_mod(3, 1, 0) == 8
    assert oracle.count_sym3_mod(3, 1, 1) == 9
    assert oracle.count_sym2_mod(5, 2, 0) == 16
    assert oracle.count_sym2_mod(5, 2, 1) == 21
    for p in (3, 7, 11, 19, 23, 31):
        assert oracle.count_sym2_mod(p, 1, 0) == 0
        assert oracle.count_sym2_mod(p, 1, 1) == p + 1


def test_a357127_conjecture1_sum_identity_and_gcd_obstruction() -> None:
    ce = []
    for n in range(2, 600):
        p = oracle.a357127(n)
        if p > 1:
            m = p - n - 1
            assert m >= 2
            assert oracle.a357127(m) == p
            if n < m:
                qn = n * n + n + 1
                qm = m * m + m + 1
                g = math.gcd(qn, qm)
                assert g == p * math.gcd(qn // p, m - n)
                if g != p:
                    ce.append((n, m, p, g))
    assert ce[0] == (35, 61, 97, 1261)
    assert 1261 == 97 * 13


def test_mo217457_exact_period3_determinants() -> None:
    d1, d2 = oracle.compute_mo217457_dets(9)
    assert d1[:6] == [Fraction(x) for x in (1, 16, 10, 1, 16, 10)]
    assert d2[:4] == [Fraction(x) for x in (-7, -1, -16, -10)]
    # Both monotonicity conjectures fail strictly:
    assert d1[1] > d1[2]
    assert d2[0] < d2[1]


def test_w5_ame6_exact_and_negative_tamper() -> None:
    cuts, paulis, ok = oracle.verify_w5_ame6()
    assert cuts == 20
    assert paulis == 693
    assert ok


def test_differential_cross_engine_agreement() -> None:
    poly = json.loads((ROOT / "results" / "polyglot_stack_report.json").read_text(encoding="utf-8"))
    assert poly["all_passed"] is True
    assert len(poly["engines"]) == 11
    for name, info in poly["engines"].items():
        assert info["pass"] is True, f"Engine {name} did not pass"

    # Cross-engine agreement on OEIS A357127 counterexample count up to 5000 (206)
    assert poly["engines"]["rust_safe"]["parsed"]["a357127_conj2_counterexample_count"] == 206
    assert poly["engines"]["zig"]["parsed"]["a357127_conj2_ce"] == 206
    assert poly["engines"]["iso_c11"]["parsed"]["a357127_conj2_ce"] == 206
    assert poly["engines"]["cpp20_constexpr"]["parsed"]["a357127_conj2_ce"] == 206

    # Bit-exact QRNG <-> Moonlab mixer match
    assert poly["engines"]["qrng_c11"]["bit_exact_moonlab_match"] is True
    assert (
        poly["engines"]["moonlab_wasm"]["parsed"]["mixer_first5"]
        == poly["engines"]["qrng_c11"]["parsed"]["first5"]
    )

    # QGTL Fubini-Study orthogonality & geodesic metric
    qgtl = json.loads((ROOT / "results" / "qgtl_ame6_metric_report.json").read_text(encoding="utf-8"))
    assert qgtl["orth_pairs"] == 171
    assert qgtl["max_orth_dev"] < 1e-12
    assert qgtl["geodesic_max_g_tt_err"] < 1e-6
    assert qgtl["all_passed"] is True


def test_zero_private_security_payload_leak() -> None:
    """Ensure NO weaponized LTS bypass payloads or private GHSA drafts exist inside the public repo."""
    forbidden_substrings = [
        "GHSA_DRAFT",
        "OMA.answer_bypass_poc",
        "sorry -- exploit",
    ]
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        if any(part in path.parts for part in (".git", ".lake", "target", "build", "third_party", "__pycache__")):
            continue
        if path.suffix.lower() in {".png", ".pdf", ".wasm", ".olean", ".exe", ".o", ".tar", ".gz"}:
            continue
        if path == Path(__file__).resolve():
            continue
        txt = path.read_text(encoding="utf-8", errors="ignore")
        for tok in forbidden_substrings:
            assert tok not in txt, f"Forbidden private disclosure token {tok!r} in {path}"


@settings(max_examples=80, deadline=None)
@given(n=st.integers(min_value=2, max_value=2000))
def test_property_a357127_universal_conjecture1_and_gcd(n: int) -> None:
    """Hypothesis property test: Bouras Conjecture 1 and exact GCD obstruction hold for all n >= 2."""
    p = oracle.a357127(n)
    if p > 1:
        m = p - n - 1
        assert 2 <= m < p and m != n
        assert oracle.a357127(m) == p
        qn = n * n + n + 1
        qm = m * m + m + 1
        assert qn % p == 0 and qm % p == 0
        assert math.gcd(qn, qm) == p * math.gcd(qn // p, abs(m - n))


@settings(max_examples=80, deadline=None)
@given(
    n_dim=st.integers(min_value=1, max_value=5),
    data=st.data(),
)
def test_property_scott_purity_frobenius_lower_bound(n_dim: int, data: st.DataObject) -> None:
    """Hypothesis property test: T^2 <= N * P for every integer Hermitian matrix rho."""
    diag = [data.draw(st.integers(min_value=-20, max_value=20)) for _ in range(n_dim)]
    t_val = sum(diag)
    p_val = sum(d * d for d in diag)
    for i in range(n_dim):
        for j in range(i + 1, n_dim):
            re = data.draw(st.integers(min_value=-10, max_value=10))
            im = data.draw(st.integers(min_value=-10, max_value=10))
            p_val += 2 * (re * re + im * im)
    assert t_val * t_val <= n_dim * p_val


@settings(max_examples=80, deadline=None)
@given(
    u=st.integers(min_value=2, max_value=40),
    v=st.integers(min_value=1, max_value=39),
)
def test_property_routh_pythagorean_sign_separation(u: int, v: int) -> None:
    """Hypothesis property test: exact roots of lam^2 - (2 - e^{it})*lam + (1 - e^{it})^2 = 0 obey C-sign law."""
    import cmath

    if u <= v:
        return
    c_val = u * u - v * v
    s_val = 2 * u * v
    d_val = u * u + v * v
    assert c_val * c_val + s_val * s_val == d_val * d_val
    # Case +C > 0: one root strictly negative real part, one positive
    z_pos = complex(c_val / d_val, s_val / d_val)
    b_pos = -(2.0 - z_pos)
    c_pos = (1.0 - z_pos) ** 2
    disc_pos = cmath.sqrt(b_pos * b_pos - 4.0 * c_pos)
    r1, r2 = (-b_pos + disc_pos) / 2.0, (-b_pos - disc_pos) / 2.0
    assert min(r1.real, r2.real) < -1e-12
    # Case -C < 0: both roots strictly positive real part
    z_neg = complex(-c_val / d_val, s_val / d_val)
    b_neg = -(2.0 - z_neg)
    c_neg = (1.0 - z_neg) ** 2
    disc_neg = cmath.sqrt(b_neg * b_neg - 4.0 * c_neg)
    q1, q2 = (-b_neg + disc_neg) / 2.0, (-b_neg - disc_neg) / 2.0
    assert q1.real > 1e-12 and q2.real > 1e-12
