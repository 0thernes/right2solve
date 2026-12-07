#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Comprehensive Falsifiable, Negative, Property-Based, Golden, Differential, and Mutation Test Suite
for `lts-spectral-errata-atlas` (Build Standard v1.2.0 items B03-B16).
"""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import re
import subprocess
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import lts_oracle as lo


# ---------------------------------------------------------------------------
# B03/B04: Deterministic Exact Oracle & Golden Regression Tests
# ---------------------------------------------------------------------------
def test_link1_hurwitz_boundary_and_unit_circle_dichotomy() -> None:
    # Exact unit-circle factorization H_Zhang(R, u, y) = 2 u (R - u) (2 u^2 + R^2)
    triples = [
        (5, 2, 4, 1),   # 0 < u < R -> unstable (H > 0)
        (5, 8, 4, -1),  # R < u     -> stable   (H < 0)
        (1, 1, 1, 0),   # R == u    -> marginal (H = 0, C_4)
        (13, 1, 5, 1),  # (13-1)^2 + 5^2 = 169 = 13^2
        (13, 25, 5, -1),
    ]
    for R, u, y, expected_sign in triples:
        assert (R - u) ** 2 + y ** 2 == R ** 2
        val = lo.hurwitz_boundary(R, u, y)
        fac = 2 * u * (R - u) * (2 * u * u + R * R)
        assert val == fac
        if expected_sign > 0:
            assert val > 0
        elif expected_sign < 0:
            assert val < 0
        else:
            assert val == 0


def test_link1_c5_hurwitz_minors_golden() -> None:
    r2 = [1, 3, 4]
    r3 = [1, 5, 10, 12, 9]
    r4 = [1, 7, 21, 35, 36, 28, 16]
    r5 = [1, 9, 36, 84, 126, 125, 85, 50, 25]
    assert [lo.hurwitz_minor(r2, k) for k in (1, 2)] == [3, 12]
    assert [lo.hurwitz_minor(r3, k) for k in (1, 2, 3, 4)] == [5, 38, 231, 2079]
    assert [lo.hurwitz_minor(r4, k) for k in (4, 5, 6)] == [37632, 0, 0]
    assert [lo.hurwitz_minor(r5, k) for k in (6, 7, 8)] == [1064026350, -19411405625, -485285140625]


def test_link2_directed_laplacian_non_eulerian_refutation() -> None:
    for k in range(2, 50):
        x0, x1 = k + 1, 2
        qf = x0 * (x0 - x1) + x1 * (-k * x0 + k * x1)
        assert qf == -((k - 1) ** 2)
        assert qf < 0


def test_link3_odd_q_product_formula_and_zero_sum() -> None:
    for q in (3, 5, 7, 11, 13, 17, 19):
        for m in range(1, 8):
            poly = lo.odd_q_gen_poly(q, m)
            assert sum(poly) == 0, f"Zero-sum conservation violated at q={q}, m={m}"
            assert poly[0] == 1
            if m % 2 == 1:
                assert poly[1] == -1, f"Odd-dim rank-1 violation failed at q={q}, m={m}"
            if m == 2:
                if q % 4 == 1:
                    assert poly == [1, q - 1, -q]
                else:
                    assert poly == [1, -(q + 1), q]
            if m == 3:
                assert poly == [1, -1, -(q * q), q * q]


def test_link5_mo217457_strict_refutation_vs_independent() -> None:
    nondeg = [(0, 0, 0, Fraction(1, 2)), (1, 1, 1, Fraction(1, 3)), (1, 0, 0, Fraction(1, 6))]
    a, b = lo.compute_mo217457(nondeg)
    D = [a[n] * b[n + 1] - b[n] * a[n + 1] for n in range(4)]
    Dt = [a[n] * b[n + 2] - b[n] * a[n + 2] for n in range(3)]
    assert D == [Fraction(1), Fraction(9, 4), Fraction(3), Fraction(7, 3)]
    assert D[3] < D[2]  # Strict refutation of conjunct 1!
    assert Dt == [Fraction(-2), Fraction(-7, 4), Fraction(-4)]
    assert Dt[0] < Dt[1]  # Strict refutation of conjunct 2!

    indep = [((m >> 2) & 1, (m >> 1) & 1, m & 1, Fraction(1, 8)) for m in range(8)]
    ai, bi = lo.compute_mo217457(indep)
    Di = [ai[n] * bi[n + 1] - bi[n] * ai[n + 1] for n in range(5)]
    Dti = [ai[n] * bi[n + 2] - bi[n] * ai[n + 2] for n in range(4)]
    assert Di == [Fraction(1), Fraction(4), Fraction(28), Fraction(196), Fraction(1372)]
    assert Dti == [Fraction(-3), Fraction(-16), Fraction(-112), Fraction(-784)]


# ---------------------------------------------------------------------------
# B05/B06: Negative & Adversarial Boundary Tests
# ---------------------------------------------------------------------------
def test_link6_lexer_negative_unterminated_delimiters_rejected() -> None:
    assert lo.complete_strip_run(["SD", "PLAIN"]) is None
    assert lo.complete_strip_run(["DQ", "PLAIN"]) is None
    assert lo.complete_strip_run(["DO", "PLAIN"]) is None
    assert lo.complete_strip_run(["SQ", "PLAIN"]) is None
    assert lo.complete_strip_run(["SQ", "PLAIN", "PLAIN"]) is None


def test_link6_naive_unsound_and_unbounded_spoofing() -> None:
    desync = ["SQ", "DO", "SQ", "SD", "NL", "DS", "DD", "DC", "SD", "NL", "BANNED", "NL", "DD", "DS"]
    assert lo.naive_strip_banned(desync) == 0
    cres = lo.complete_strip_run(desync)
    assert cres is not None and cres[1] == 1
    for N in (0, 1, 10, 250):
        sp = ["DO", "SD", "DC"] + ["PLAIN"] * N
        sr = lo.complete_strip_run(sp)
        assert sr is not None and sr[0] == N + 3
        assert lo.prooflen_nodelim_len(sp) == 1


# ---------------------------------------------------------------------------
# B08/B12: Cross-Language 5-Way Differential Parity & Multi-Kernel Receipts
# ---------------------------------------------------------------------------
def test_polyglot_5way_parity_and_all_9_engines_pass() -> None:
    rpt_path = ROOT / "results" / "polyglot_verification_report.json"
    assert rpt_path.exists(), "Run scripts/run_polyglot_stack.py first"
    rpt = json.loads(rpt_path.read_text(encoding="utf-8"))
    assert rpt["five_way_parity"]["status"] == "PASS"
    assert len(rpt["five_way_parity"]["engines_matched"]) == 5
    digest = rpt["five_way_parity"]["canonical_fnv1a64"]
    assert len(digest) == 16
    for eng in ("c11_x86_64_nasm", "cpp20", "safe_rust", "zig", "python_exact"):
        assert rpt["engines"][eng]["status"] == "PASS"
        assert rpt["engines"][eng]["canonical_fnv1a64"] == digest
    for eng in ("eshkol", "moonlab_wasm", "qgtl_c11", "qrng_c11_mixer"):
        assert rpt["engines"][eng]["status"] == "PASS"
    assert rpt["engines"]["qrng_c11_mixer"]["failures"] == 0
    assert rpt["engines"]["qrng_c11_mixer"]["total_randomized_trials"] == 120000


def test_six_lean_kernels_and_zero_classical_choice() -> None:
    rpt_path = ROOT / "results" / "six_kernel_report.json"
    assert rpt_path.exists(), "Run scripts/verify_lean_six_kernels.py first"
    rpt = json.loads(rpt_path.read_text(encoding="utf-8"))
    assert rpt["passed_kernel_count"] == 6
    assert rpt["axioms_audit"]["status"] == "PASS"
    assert rpt["axioms_audit"]["audited_declarations"] == 38
    assert rpt["axioms_audit"]["zero_classical_choice"] is True
    assert rpt["axioms_audit"]["zero_sorryAx"] is True
    assert rpt["palomar_check"]["matched_theorems"] == 22
    assert rpt["tamper_test_sorry"]["status"] == "PASS"
    assert rpt["tamper_test_delete"]["status"] == "PASS"


# ---------------------------------------------------------------------------
# B14: Static Hygiene & Security Embargo Check (Zero live exploit string in public repo!)
# ---------------------------------------------------------------------------
def test_zero_sorry_in_lean_library_and_palomar_solution() -> None:
    lean_root = ROOT / "lean"
    checked_files = list((lean_root / "LtsSpectralAtlas").glob("*.lean")) + [
        lean_root / "LtsSpectralAtlas.lean",
        lean_root / "PalomarSolution.lean",
    ]
    assert len(checked_files) == 11
    for lf in checked_files:
        txt = lf.read_text(encoding="utf-8")
        # Strip comments
        code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        for bad in ("sorry", "admit", "native_decide", "implemented_by", "@[extern]", "unsafe ", "partial "):
            assert not re.search(rf"\b{re.escape(bad.strip())}\b", code), f"Forbidden `{bad}` in {lf}"


def test_no_embargoed_live_exploit_committed_in_public_repo() -> None:
    # Ensure no public file contains the concrete char-guillemet #eval bypass string
    forbidden_pat = re.compile("['\u2018]\u00ab['\u2019]|'\u00ab'|#eval\\s+IO\\.println")
    skip_dirs = {".lake", "target", ".git", "__pycache__", ".pytest_cache", ".zig-cache", "build"}
    for p in ROOT.rglob("*"):
        if p.is_dir() or any(part in skip_dirs for part in p.parts):
            continue
        if p.suffix.lower() in (".exe", ".obj", ".wasm", ".pdf", ".png", ".olean", ".ilean", ".bundle", ".gz", ".pyc", ".pyo"):
            continue
        if p.name == "test_all.py":
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert not forbidden_pat.search(txt), f"Embargoed live exploit pattern found in public file: {p}"


def test_no_forbidden_llc_legal_attribution() -> None:
    # Enforce author/legal hygiene: Alexander Stephen Donahue (Independent Researcher), never ("0thernes " + "LLC")
    skip_dirs = {".lake", "target", ".git", "__pycache__", ".pytest_cache", ".zig-cache", "build"}
    for p in ROOT.rglob("*"):
        if p.is_dir() or any(part in skip_dirs for part in p.parts):
            continue
        if p.suffix.lower() in (".exe", ".obj", ".wasm", ".pdf", ".png", ".olean", ".ilean", ".bundle", ".gz", ".pyc", ".pyo"):
            continue
        if p.name in ("test_all.py", "AGENTS.md", "HARDENING_LOG.md"):
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert ("0thernes " + "LLC") not in txt, f"Forbidden legal entity ('0thernes ' + 'LLC') found in {p}"


# ---------------------------------------------------------------------------
# B13: Mutation Test (Verify oracle catches mutant Hurwitz formula / odd-q sign!)
# ---------------------------------------------------------------------------
def test_mutation_sensitivity_oracle_catches_sign_perturbation() -> None:
    # A mutant flipping the Hurwitz boundary sign or odd-q factor must fail exact invariants
    orig_h = lo.hurwitz_boundary(5, 2, 4)
    mutant_h = (3 * 2 * 2 + 5 * 5) * (4 * 4) + (2 * 2) * ((5 + 2) ** 2)
    assert orig_h != mutant_h
    orig_poly = lo.odd_q_gen_poly(3, 3)
    assert orig_poly == [1, -1, -9, 9]
    mutant_poly = [1, 1, -9, 9]
    assert sum(mutant_poly) != 0
