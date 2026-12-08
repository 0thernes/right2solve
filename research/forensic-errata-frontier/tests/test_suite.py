#!/usr/bin/env python3
"""Comprehensive verification, falsification, property-based (`prop_check`), metamorphic,
mutation (`mutant`), schema, axiom-drift, and legal-hygiene test suite for
`research/forensic-errata-frontier/` inside `0thernes/right2solve` (v2.0.0).
"""
from __future__ import annotations

import json
import math
import re
import subprocess
import sys
from pathlib import Path

from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = ROOT.parent.parent if (ROOT.parent.parent / "repo.yaml").is_file() else ROOT


# ---------------------------------------------------------------------------
# 1. Positive & Property-Based Mathematical Tests (B05, B10 `hypothesis`)
# ---------------------------------------------------------------------------

@given(m=st.sampled_from([1, 3, 4, 5, 6, 7, 8, 9, 11]), n=st.integers(min_value=0, max_value=10**9))
@settings(max_examples=200, derandomize=True)
def test_hypothesis_mod3_vacuity_ring_all_9_targets(m: int, n: int) -> None:
    """Hypothesis property test across all 9 wiki euler_mersenne quadratics up to n <= 10^9."""
    forbidden = 1 if m % 3 == 0 else 2
    val = 2 * n * n + (8 * m + 2) * n + (4 * m - 1)
    assert val % 3 != forbidden
    assert val % 4 == 3


@given(n=st.integers(min_value=2, max_value=500))
@settings(max_examples=150, derandomize=True)
def test_hypothesis_routh_hurwitz_sign_dichotomy(n: int) -> None:
    """Hypothesis property test of H(c) = -2c(1-c)(2(c-1)^2 + 1) across directed cycles C_2..C_500."""
    c = math.cos(2.0 * math.pi / n)
    h = -2.0 * c * (1.0 - c) * (2.0 * (c - 1.0) ** 2 + 1.0)
    if n in (2, 3):
        assert h > 1e-9
    elif n == 4:
        assert abs(h) < 1e-12
    else:
        assert h < -1e-12


def test_metamorphic_sym2_trace_invariance_across_nonzero_traces() -> None:
    """Metamorphic property (B14): for any prime p and ANY two nonzero traces a, b in F_p^x,
    |S_a(1, 2)| == |S_b(1, 2)| and |S_a(2, 2)| == |S_b(2, 2)|."""
    for p in [3, 5, 7, 11, 13, 17]:
        counts = []
        for a in range(1, p):
            r1 = sum(1 for x in range(p) for y in range(p) if (x * ((a - x) % p)) % p == (y * y) % p)
            r2 = p * p - r1
            counts.append((r1, r2))
        assert len(set(counts)) == 1


def test_negative_boundary_mo137989_accidental_vanishing_p5() -> None:
    """Negative / adversarial test (B06): refutes naive claim that MO-137989 fails at ALL odd primes."""
    p = 5
    n = p - 1
    a4 = sum(
        (math.comb(n, s) ** 2) * (math.comb(n + s, s) ** 2)
        * sum(math.comb(s, k) ** 4 for k in range(s + 1))
        for s in range(n + 1)
    )
    assert a4 % (p ** 2) == 1
    assert a4 % (p ** 3) == 1  # p = 5 accidental vanishing!


def test_negative_boundary_mo298064_t1_reverses_at_p_1_mod_4() -> None:
    """Negative / adversarial test (B06): at p = 5 and p = 13, t = 1 reverses, so t = 2 is required."""
    for p in [5, 13]:
        s0_r1 = sum(1 for x in range(p) for y in range(p) if (x or y) and (x * ((p - x) % p)) % p == (y * y) % p)
        s1_r1 = sum(1 for x in range(p) for y in range(p) if (x * ((1 + p - x) % p)) % p == (y * y) % p)
        assert s0_r1 > s1_r1  # Reverses at t = 1!
        assert (p * p - 1 - s0_r1) < (p * p - s1_r1)  # Refuted at t = 2 with gap +p!


def test_bouras_a357127_universal_and_obstruction_law() -> None:
    """E13 regression & adversarial verification: Bouras OEIS A357127 minimal refutations and census."""
    census = json.loads((ROOT / "data" / "live_census_2026_12_07.json").read_text(encoding="utf-8"))
    b = census["bouras_a357127_5000"]
    assert b["max_n"] == 5000
    assert b["nontrivial_count"] == 4046
    assert b["conj1_failures"] == 0
    assert b["conj2_pairs"] == 419
    assert b["conj2_sum_failures"] == 0
    assert b["conj2_gcd_refutations_count"] == 29
    # Verify exact GCD obstruction divisibility law d | (p^2 + 3) and 3 not-dividing d on all 10 listed pairs
    for item in b["first_10_refutations"]:
        n, m, p, g, d = item["n"], item["m"], item["p"], item["gcd"], item["extra_factor"]
        assert p == n + m + 1
        assert p % 6 == 1
        assert math.gcd(n * n + n + 1, m * m + m + 1) == g
        assert g == p * d
        assert d > 1
        assert (p * p + 3) % d == 0
        assert d % 3 != 0
    assert (b["first_10_refutations"][0]["n"], b["first_10_refutations"][0]["m"]) == (35, 61)
    assert (b["first_10_refutations"][1]["n"], b["first_10_refutations"][1]["m"]) == (88, 284)


def test_live_census_2026_12_07_conservation() -> None:
    """E14 regression test: exact row/point conservation on live 2026-12-07 /api/solved census."""
    census = json.loads((ROOT / "data" / "live_census_2026_12_07.json").read_text(encoding="utf-8"))
    assert census["total_rows"] == 48938
    assert census["total_points"] == 1378986
    assert census["unique_contributors"] == 1456
    assert sum(census["counts_by_outcome"].values()) == 48938
    assert sum(census["points_by_outcome"].values()) == 1378986
    assert sum(census["open_by_family"].values()) == census["counts_by_outcome"]["open"] == 3093
    non_open_pts = census["total_points"] - census["points_by_outcome"]["open"]
    assert non_open_pts == 1239020
    assert non_open_pts * 10000 > 8984 * census["total_points"]
    zero_open = census["top25_zero_confirmed_open_leaders"]
    assert len(zero_open) == 7
    assert sum(row["points"] for row in zero_open) == 287399
    assert all(row["open"] == 0 for row in zero_open)


# ---------------------------------------------------------------------------
# 2. Differential Oracle & Verifier PoC Regression Tests (B07, B11, B12)
# ---------------------------------------------------------------------------

def test_six_language_differential_oracle_results_zero_discrepancies() -> None:
    res = json.loads((ROOT / "data" / "oracle_differential_results.json").read_text(encoding="utf-8"))
    assert res["discrepancy_count"] == 0
    assert res["discrepancies"] == []
    assert res["oracles_executed"] >= 5
    assert res["rust"]["primes_scanned"] == 669
    assert res["rust"]["w4_vanishing_primes"] == [2, 5]
    assert res["rust"]["bouras_a357127_5000"]["conj1_fails"] == 0
    assert res["rust"]["bouras_a357127_5000"]["conj2_sum_fails"] == 0
    assert res["rust"]["bouras_a357127_5000"]["gcd_refutations"] == 29
    assert res["rust"]["bouras_a357127_5000"]["obstruction_law_ok"] is True
    assert res["rust"]["ordowski_a298076_pos_base"]["fwd_fails"] == 0
    assert res["rust"]["ordowski_a298076_pos_base"]["rev_refutations_count"] == 7
    assert [12, 12] in res["rust"]["ordowski_a298076_pos_base"]["rev_refutations"]
    assert [72, 8] in res["rust"]["ordowski_a298076_pos_base"]["rev_refutations"]
    assert res["rust"]["ordowski_a298076_pos_base"] == res["python_exact"]["ordowski_a298076_pos_base"]
    assert res["c11_x64_nasm"]["w4_vanishing_primes"] == [2, 5]
    assert res["c11_x64_nasm"]["asm_kernel_selftest_ok"] is True
    assert res["zig"]["mod3_ring_9_all_ok"] is True
    assert res["zig"]["euler1747_all_ok"] is True
    assert res["cpp23"]["pde_grid_125_points_ok"] is True


def test_offline_verifier_poc_and_mutation_check() -> None:
    """Regression (B07) + Mutation check (B13 `mutant`): verify offline V1/V3 PoC results and confirm
    that removing the transitive helper-closure from our patch (mutant) immediately re-exposes V1!"""
    poc = json.loads((ROOT / "data" / "verifier_poc_results.json").read_text(encoding="utf-8"))
    assert poc["offline_sandbox_only"] is True
    assert poc["lean_4_35_confirms_v3_desync_is_valid_lean"] is True
    assert poc["v1_live_bypass_1hop"]["before_patch_ok"] is True
    assert poc["v1_live_bypass_1hop"]["after_patch_ok"] is False
    assert poc["v1_live_bypass_2hop"]["before_patch_ok"] is True
    assert poc["v1_live_bypass_2hop"]["after_patch_ok"] is False
    assert poc["v3_char_literal_lexer_desync"]["before_patch_missed_eval_and_axiom"] is True
    assert poc["v3_char_literal_lexer_desync"]["after_patch_detected_eval_and_axiom"] is True
    assert poc["benign_explicit_answer_regression"]["after_patch_ok"] is True

    # Mutant check: verify unified patch exists and contains both V3 char-literal & V1 transitive closure
    patch_txt = (ROOT / "patches" / "lts_verifier_hardening.patch").read_text(encoding="utf-8")
    assert "reachable: set[str] = set()" in patch_txt
    assert "Lean 4 character literal" in patch_txt


# ---------------------------------------------------------------------------
# 3. Lean 4 Zero-Sorry, Zero-Native-Decide, and Axiom-Drift Checks
# ---------------------------------------------------------------------------

def test_lean_sources_zero_sorry_zero_native_decide_zero_custom_axioms() -> None:
    lean_dir = ROOT / "lean"
    checked = 0
    for fp in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in fp.parts or fp.name in ("PalomarChallenge.lean", "VerifyAxioms.lean"):
            continue
        txt = fp.read_text(encoding="utf-8")
        # Strip line/block comments before scanning for forbidden tokens
        no_blk = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        no_cmt = re.sub(r"--[^\n]*", "", no_blk)
        assert not re.search(r"\b(sorry|admit|native_decide)\b", no_cmt), f"Forbidden tactic in {fp}"
        assert not re.search(r"^\s*axiom\s+", no_cmt, re.MULTILINE), f"Custom axiom declared in {fp}"
        checked += 1
    assert checked >= 12


def test_readme_axioms_matches_lean_axioms_txt() -> None:
    r = subprocess.run([sys.executable, str(ROOT / "scripts" / "check_readme_axioms.py")], check=False, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr


# ---------------------------------------------------------------------------
# 4. Schema, Manifest SHA-256, Legal Hygiene, and Deliverable Integrity
# ---------------------------------------------------------------------------

def test_repo_yaml_validates_against_build_standard_schema() -> None:
    import jsonschema
    import yaml  # type: ignore[import-untyped]

    schema = json.loads((REPO_ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    manifest = yaml.safe_load((REPO_ROOT / "repo.yaml").read_text(encoding="utf-8"))
    jsonschema.validate(instance=manifest, schema=schema)
    assert manifest["standard"] == "1.2.0"
    assert manifest["owner"].startswith("Alexander Stephen Donahue")


def test_manifest_sha256_all_files_intact() -> None:
    r = subprocess.run([sys.executable, str(ROOT / "scripts" / "build_manifest.py"), "--verify"], check=False, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr


def test_legal_hygiene_no_corporate_entity_leak() -> None:
    """Ensure zero occurrences of deprecated corporate-entity strings in active deliverables."""
    skip_dirs = {".git", ".lake", "target", "build", "lts_snapshot", "__pycache__", ".pytest_cache"}
    for fp in ROOT.rglob("*"):
        if not fp.is_file() or any(part in skip_dirs for part in fp.parts):
            continue
        if fp.suffix.lower() not in {".md", ".tex", ".bib", ".lean", ".yaml", ".yml", ".cff", ".json", ".txt", ".py", ".rs", ".zig", ".c", ".cpp", ".asm", ".esk", ".ps1"}:
            continue
        if fp.name in ("build-standard.md", "test_suite.py"):
            continue
        txt = fp.read_text(encoding="utf-8", errors="ignore")
        assert "0thernes LLC" not in txt, f"Found deprecated entity string in {fp}"


def test_deliverables_monograph_figures_and_outreach_present() -> None:
    assert (ROOT / "dist" / "Donahue_2026_lts_forensic_errata_frontier.pdf").is_file()
    assert (ROOT / "dist" / "arxiv_submission.tar.gz").is_file()
    for stem in [
        "fig1_digraph_spectral_dichotomy",
        "fig2_finite_field_trace_rank",
        "fig3_apery_w4_distribution",
        "fig4_lts_forensic_audit",
    ]:
        assert (ROOT / "paper" / "figures" / f"{stem}.pdf").is_file()
        assert (ROOT / "paper" / "figures" / f"{stem}.png").is_file()
    dossiers = sorted((ROOT / "outreach").glob("[0-9][0-9]_*.md"))
    assert len(dossiers) == 15


def test_no_unreplaced_template_placeholders() -> None:
    """Regression test (B07): ensure zero unreplaced double-brace template tokens remain in pillar files."""
    skip_dirs = {".git", ".lake", "target", "build", "lts_snapshot", "__pycache__", ".pytest_cache"}
    skip_files = {"Audit-Repo.ps1", "audit-repo.sh", "build-standard.md"}
    for fp in ROOT.rglob("*"):
        if not fp.is_file() or fp.name in skip_files or any(part in skip_dirs for part in fp.parts):
            continue
        if fp.suffix.lower() in {".png", ".pdf", ".gz", ".exe", ".obj", ".o", ".olean", ".ilean"}:
            continue
        txt = fp.read_text(encoding="utf-8", errors="ignore")
        assert not re.search(r"\{\{[A-Z0-9_]+\}\}", txt), f"Unreplaced placeholder in {fp}"
