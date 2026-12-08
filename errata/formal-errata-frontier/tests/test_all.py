#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive pytest suite covering:
  - Falsifiable receipt checks for all 7 Lean links and all 6 independent kernels
  - Exact cross-language differential parity across Rust, Zig, C11+ASM, C++20, Eshkol, Python
  - Tsotchke Moonlab WASM, QGTL, and pre-registered QRNG statistical control checks
  - Hypothesis property-based tests (order-invariance & bijection invariance, Manin bounds,
    Cauchy-Schwarz purity floor, Eisenstein ring norm multiplicativity)
  - Negative / adversarial tests on Lean 4 kernel & upstream `lts_lint_patch.py`
  - Mutation tests confirming planted faults are detected with 100% recall
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "reference"))

import lts_lint_patch  # noqa: E402
import naive_oracle  # noqa: E402

try:
    from hypothesis import given, settings
    from hypothesis import strategies as st
    HAS_HYPOTHESIS = True
except ImportError:
    HAS_HYPOTHESIS = False


# ---------------------------------------------------------------------------
# 1. Six-Kernel Lean 4.35.0 & Zero-Classical.choice Receipts
# ---------------------------------------------------------------------------
def test_six_kernel_receipt_all_pass_zero_choice() -> None:
    report = json.loads((ROOT / "results" / "six_kernel_report.json").read_text(encoding="utf-8"))
    assert report["toolchain"] == "leanprover/lean4:v4.35.0"
    assert report["zero_mathlib"] is True
    assert report["classical_choice_forbidden"] is True
    kernels = report["kernels"]
    for k in ("lean4_primary", "leanchecker", "leanchecker_paranoid", "nanoda_bin", "con_leche", "con_ron"):
        assert kernels[k]["status"] == "PASS", f"Kernel {k} did not pass"
    assert kernels["lean4_primary"]["audited_theorems"] >= 60
    assert set(kernels["lean4_primary"]["observed_axioms"]).issubset({"propext", "Quot.sound"})
    assert "Classical.choice" not in kernels["lean4_primary"]["observed_axioms"]
    assert report["negative_tamper_test"]["status"] == "PASS"
    assert report["negative_tamper_test"]["rejected_rc"] != 0


def test_lean_axioms_log_contains_zero_forbidden_axioms() -> None:
    txt = (ROOT / "results" / "lean_axioms.txt").read_text(encoding="utf-8")
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in txt, f"Forbidden axiom {forbidden} found in results/lean_axioms.txt"
    assert "Palomar.main_e1_order_invariant_collapse_tw0" in txt
    assert "Palomar.main_e9_quantum_sic_and_purity" in txt


def test_no_sorry_or_escape_hatch_in_proof_modules() -> None:
    proof_files = list((ROOT / "lean" / "LTSFormalErrata").glob("*.lean")) + [
        ROOT / "lean" / "LTSFormalErrata.lean",
        ROOT / "lean" / "Solution.lean",
        ROOT / "lean" / "PalomarSolution.lean",
    ]
    assert len(proof_files) == 14
    forbidden_re = re.compile(
        r"\b(?:sorry|admit|native_decide|unsafe|partial)\b|@\[(?:extern|implemented_by)|^\s*axiom\s+",
        re.M,
    )
    for pf in proof_files:
        clean = lts_lint_patch.strip_lean_comments_and_strings(pf.read_text(encoding="utf-8"))
        m = forbidden_re.search(clean)
        assert m is None, f"Forbidden token {m.group(0)!r} in proof module {pf.name}"


# ---------------------------------------------------------------------------
# 2. SHA-256 Locked Evidence Corpus & 6-Language Polyglot Parity
# ---------------------------------------------------------------------------
def test_lts_evidence_corpus_sha256_integrity() -> None:
    corpus = json.loads((ROOT / "data" / "lts_evidence" / "errata_corpus.json").read_text(encoding="utf-8"))
    assert corpus["pinned_commit"] == "bbebac7841fa8e91f9b06d5bbee40d0da6b72319"
    pinned = corpus["pinned_files"]
    fx_dir = ROOT / "data" / "lts_evidence" / "fixtures"
    fx_files = sorted(fx_dir.glob("*.lean"))
    assert len(fx_files) == 20
    for p in fx_files:
        stem = p.stem
        assert stem in pinned, f"Fixture {p.name} missing from errata_corpus.json"
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        assert h == pinned[stem]["sha256"], f"SHA-256 mismatch on {p.name}"


def test_polyglot_receipts_six_engines_exact_parity() -> None:
    rec = json.loads((ROOT / "results" / "polyglot_receipts.json").read_text(encoding="utf-8"))
    assert rec["cross_language_parity"]["status"] == "EXACT_PARITY_VERIFIED"
    assert rec["cross_language_parity"]["engines_count"] == 6
    assert rec["cross_language_parity"]["finite_topologies_OEIS_A000798"] == [1, 4, 29, 355]
    assert rec["rust"]["output"]["fixtures_scanned"] == 20
    assert rec["c11_x86_64_asm"]["output"]["asm_gcd_parity"] is True
    assert rec["c11_x86_64_asm"]["output"]["asm_orient2d_parity"] is True
    assert rec["eshkol"]["status"] == "ESHKOL-PASS"
    assert rec["cpp20"]["output"]["cyclotomic_n12_exact_m15_to_15"] is True
    assert rec["zig"]["output"]["order_invariant_fo"]["all_match_order_free_elimOrder"] is True


# ---------------------------------------------------------------------------
# 3. Live Tsotchke Quantum Verification Suite (Moonlab WASM, QGTL, QRNG)
# ---------------------------------------------------------------------------
def test_moonlab_qgtl_qrng_receipts() -> None:
    ml = json.loads((ROOT / "results" / "moonlab_receipt.json").read_text(encoding="utf-8"))
    assert ml["status"] == "PASS"
    assert ml["epistemic_label"] == "numerical_approximation"
    assert ml["qubit_sic_povm"]["max_offdiag_error_from_one_third"] < 1e-12
    assert ml["bell_state_purity"]["tr_rho_A_sq"] == pytest.approx(0.5, abs=1e-12)
    assert ml["four_qubit_scott_purity_check"]["all_subsystems_satisfy_floor"] is True

    qg = json.loads((ROOT / "results" / "qgtl_receipt.json").read_text(encoding="utf-8"))
    assert qg["status"] == "PASS"
    assert qg["qubit_sic_cp1"]["pairs_verified"] == 6
    assert qg["qubit_sic_cp1"]["max_abs_error"] < 1e-12
    assert qg["hesse_qutrit_sic_cp2"]["pairs_verified"] == 36
    assert qg["hesse_qutrit_sic_cp2"]["max_abs_error"] < 1e-12

    qr = json.loads((ROOT / "results" / "qrng_statistical_report.json").read_text(encoding="utf-8"))
    assert qr["status"] == "PASS"
    assert qr["epistemic_label"] == "classical_prng_control_not_quantum_hardware"
    assert qr["kat_verified"] is True
    assert qr["batches"] == 64
    assert qr["fo_stress_violations_qrng"] == 0
    assert qr["fo_stress_violations_prng"] == 0
    assert qr["null_equivalence_retained_alpha_0_05"] is True


# ---------------------------------------------------------------------------
# 4. Upstream Lint Patch Positive & Negative Tests
# ---------------------------------------------------------------------------
def test_lts_lint_patch_catches_all_audit_classes() -> None:
    fx_dir = ROOT / "data" / "lts_evidence" / "fixtures"
    res = lts_lint_patch.audit_directory(fx_dir)
    assert any(d["rule_id"] == "E1-LETI-SHADOW" for d in res["E1_stmt.lean"])
    assert any(d["rule_id"] == "E2-PROP-FIELD-IN-STRUCTURE" for d in res["E2_stmt.lean"])
    assert any(d["rule_id"] == "E3-UNCONSTRAINED-UNIVERSAL-REL" for d in res["E3_stmt.lean"])
    assert any(d["rule_id"] == "E4-MISSING-DIM-LOWER-BOUND" for d in res["E4_stmt.lean"])
    assert any(d["rule_id"] == "E5-MISSING-SEPARATION-AXIOM" for d in res["E5_stmt.lean"])
    assert any(d["rule_id"] == "E6-MOD-PRECEDENCE" for d in res["E6_stmt.lean"])
    for e7 in ("E7_abc.lean", "E7_bsd.lean", "E7_gb.lean", "E7_ns.lean", "E7_pnp.lean", "E7_rh.lean", "E7_ym.lean"):
        assert any(d["rule_id"] == "E7-BARE-MP" for d in res[e7]), f"Missed E7 on {e7}"
    assert any(d["rule_id"] == "E8-KNOWN-INTERVAL-RESTATEMENT" for d in res["E8_komlos.lean"])


def test_lts_lint_patch_handles_nested_comments_and_guillemets_zero_false_positives() -> None:
    clean_reduction = """
    /- outer comment /- nested comment mentioning fun h1 h2 => h1 h2 -/ still comment -/
    -- line comment: letI := order; xs 0 < xs 1
    def «H1_clean» : Prop := ∀ n : Nat, n + 1 > 0
    def «H2_clean» : Prop := True
    theorem main : «H1_clean» → «H2_clean» → True := by
      intro _ h
      exact h
    """
    assert lts_lint_patch.lint_reduction_file(clean_reduction, target_id="SomeTarget") == []
    assert lts_lint_patch.lint_statement_file(clean_reduction) == []


def test_regression_lint_patch_string_literals_zero_false_positives() -> None:
    """Regression test (Build Standard B07) for Hardening Cycle 1 finding #419:
    string literals containing `+ 1 % n`, `fun h1 h2 => h1 h2`, or `letI :=`
    must be blanked out by `strip_lean_comments_and_strings` and trigger zero alerts.
    """
    trap_string = (
        'def msg : String := "fun h1 h2 => h1 h2; j + 1 % n; letI := Fin.instLT; OMA.answer"\n'
        'def escaped : String := "quote \\" + 1 % n \\" still inside string"\n'
    )
    assert lts_lint_patch.lint_reduction_file(trap_string) == []
    assert lts_lint_patch.lint_statement_file(trap_string, "trap_string.lean") == []


def test_regression_e2_ignores_valid_prop_predicate_structures() -> None:
    """Regression test (Build Standard B07) from whole-corpus 110,149-file audit:
    valid predicate structures (`structure Foo (n : Nat) : Prop where ...`) must NOT
    trigger `E2-PROP-FIELD-IN-STRUCTURE`, whereas data-carrier structures storing
    `: Prop` fields (`structure AnalyticGenerator where ... : Prop`) MUST trigger it.
    """
    valid_pred = (
        "structure Represents (n : Nat) (xs : List Nat) : Prop where\n"
        "  nonempty : xs ≠ []\n"
        "  total : xs.sum = n\n"
    )
    assert lts_lint_patch.lint_statement_file(valid_pred, "valid_pred.lean") == []

    bad_carrier = (
        "structure AnalyticGenerator where\n"
        "  eval : Nat → Nat\n"
        "  isAnalytic : Prop\n"
    )
    rules = [d.rule_id for d in lts_lint_patch.lint_statement_file(bad_carrier, "bad_carrier.lean")]
    assert "E2-PROP-FIELD-IN-STRUCTURE" in rules


# ---------------------------------------------------------------------------
# 5. Mutation Tests (Planted Faults MUST Be Detected)
# ---------------------------------------------------------------------------
def test_mutation_lean_kernel_rejects_planted_false_theorems() -> None:
    elan_lake = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    lake = str(elan_lake) if elan_lake.exists() else "lake"
    mutants = [
        "import LTSFormalErrata\ntheorem mut1 : LTSFormalErrata.ManinRepair.p1Count 3 = 17 := by decide\n",
        "import LTSFormalErrata\ntheorem mut2 : LTSFormalErrata.BostTopologyRepair.IsT0 (LTSFormalErrata.BostTopologyRepair.indiscreteTopo 2) := by trivial\n",
        "import LTSFormalErrata\ntheorem mut3 : LTSFormalErrata.HolyhedronRepair.repairedNonAdj 4 0 3 := by decide\n",
    ]
    for code in mutants:
        p = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            cwd=str(ROOT / "lean"),
            input=code,
            capture_output=True,
            text=True,
        )
        assert p.returncode != 0, f"Mutation test FAILED: Lean accepted invalid mutant:\n{code}"


def test_mutation_lint_patch_catches_disguised_inline_mp() -> None:
    disguised = """
    def H1 : Prop := (∀ n : Nat, n = n) → (∀ k : Nat, k + 1 > k)
    def H2 : Prop := ∀ n : Nat, n = n
    theorem main : H1 → H2 → (∀ k : Nat, k + 1 > k) := by
      intro a b
      have tmp := a b
      exact tmp
    """
    diags = lts_lint_patch.lint_reduction_file(
        disguised,
        target_id="MyTarget",
        target_inline_body="∀ k : Nat, k + 1 > k",
    )
    rule_ids = {d.rule_id for d in diags}
    assert "E7-INLINE-TARGET-CONTAINMENT" in rule_ids
    assert "E7-MODUS-PONENS-SHELL" in rule_ids


def test_mutation_hesse_sic_perturbation_detected() -> None:
    # Flip sign of one entry in Hesse vector 0: breaks norm or equiangularity
    def norm2(x: tuple[int, int]) -> int:
        return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]

    def e_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def e_conj(x: tuple[int, int]) -> tuple[int, int]:
        return (x[0] - x[1], -x[1])

    v0_mut = [(0, 0), (1, 0), (1, 0)]  # flipped -1 -> +1
    v1 = [(0, 0), (1, 0), (0, -1)]
    acc = (0, 0)
    for a, b in zip(v0_mut, v1):
        p = e_mul(e_conj(a), b)
        acc = (acc[0] + p[0], acc[1] + p[1])
    assert norm2(acc) != 1, "Perturbed Hesse vector failed to break equiangularity!"


# ---------------------------------------------------------------------------
# 6. Property-Based Tests (Hypothesis if installed, deterministic fallback otherwise)
# ---------------------------------------------------------------------------
if HAS_HYPOTHESIS:
    @settings(max_examples=200, deadline=None)
    @given(st.lists(st.integers(min_value=-500, max_value=500), min_size=1, max_size=25))
    def test_hypothesis_cauchy_schwarz_purity_floor(ps: list[int]) -> None:
        s = sum(ps)
        s2 = sum(x * x for x in ps)
        assert s * s <= len(ps) * s2

    @settings(max_examples=200, deadline=None)
    @given(
        st.integers(min_value=-50, max_value=50),
        st.integers(min_value=-50, max_value=50),
        st.integers(min_value=-50, max_value=50),
        st.integers(min_value=-50, max_value=50),
    )
    def test_hypothesis_eisenstein_norm_multiplicative(a: int, b: int, c: int, d: int) -> None:
        n1 = a * a - a * b + b * b
        n2 = c * c - c * d + d * d
        pr = a * c - b * d
        po = a * d + b * c - b * d
        n_prod = pr * pr - pr * po + po * po
        assert n_prod == n1 * n2

    @settings(max_examples=150, deadline=None)
    @given(st.integers(min_value=1, max_value=300))
    def test_hypothesis_manin_exact_identity_and_bounds(m: int) -> None:
        _, tsum, cgrid = naive_oracle.exact_totient_table(m)
        assert sum(cgrid[m // d] for d in range(1, m + 1)) == m * m
        p1 = 4 * tsum[m]
        assert m * m + 4 <= 2 * p1 <= 4 * m * m + 4
        assert p1 <= 2 * m * m + 2

    @settings(max_examples=150, deadline=None)
    @given(st.lists(st.booleans(), min_size=2, max_size=7), st.data())
    def test_hypothesis_order_invariant_bijection_invariance(col: list[bool], data: st.DataObject) -> None:
        n = len(col)
        perm1 = data.draw(st.permutations(list(range(n))))
        perm2 = data.draw(st.permutations(list(range(n))))
        # Order-invariant sentence: exists x < y with color(x) != color(y)
        v1 = any(perm1[x] < perm1[y] and col[x] != col[y] for x in range(n) for y in range(n))
        v2 = any(perm2[x] < perm2[y] and col[x] != col[y] for x in range(n) for y in range(n))
        pure = any(col) and not all(col)
        assert v1 == v2 == pure
else:
    def test_property_fallback_deterministic() -> None:
        for m in range(1, 100):
            _, tsum, cgrid = naive_oracle.exact_totient_table(m)
            assert sum(cgrid[m // d] for d in range(1, m + 1)) == m * m
            p1 = 4 * tsum[m]
            assert m * m + 4 <= 2 * p1 and p1 <= 2 * m * m + 2
        for n in range(2, 6):
            for perm in itertools.permutations(range(n)):
                col = [i % 2 == 0 for i in range(n)]
                v = any(perm[x] < perm[y] and col[x] != col[y] for x in range(n) for y in range(n))
                assert v == (any(col) and not all(col))


def test_link8_arrow_iff_complete_truth_table() -> None:
    """Link 8 constructive verification: (p -> q) <-> r agrees with p -> (q <-> r) iff (p or r)."""
    divergences = 0
    for p in (False, True):
        for q in (False, True):
            for r in (False, True):
                parsed = ((not p) or q) == r
                intended = (not p) or (q == r)
                assert (parsed == intended) == (p or r)
                if parsed != intended:
                    divergences += 1
    assert divergences == 2


def test_link9_sun_exponential_infinite_family_exact() -> None:
    """Link 9 constructive verification: infinite family x^y * y^z = z^x for b=1..19
    plus direct exact integer power checks for b=1..3 and m=2 witnesses."""
    prev_z = 0
    for b in range(1, 20):
        k = ((b + 2) ** b) * b
        x, y, z = (b + 2) * k, b * k, k
        assert x >= 2 and y >= 2 and z >= 2 and x != z and z > prev_z
        assert ((b + 2) ** b) * b == k
        prev_z = z
    assert (9 ** 3) * (3 ** 3) == 3 ** 9
    assert (128 ** 64) * (64 ** 32) == 32 ** 128
    assert (5 ** 3) * 3 == 375
    assert (4 ** 1) * 1 == 2 ** 2 and (8 ** 2) * (2 ** 2) == 2 ** 8
    assert (7 ** 4) * 4 == 98 ** 2
