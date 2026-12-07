"""Verification suite for errata/formal-errata-sentinel & standalone discovery papers in 0thernes/right2solve."""
from __future__ import annotations

import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
SUITE = ROOT / "errata" / "formal-errata-sentinel"
DIST = ROOT / "dist"


def test_sentinel_discoveries_manifest_sha256_and_rfc3161() -> None:
    man_p = DIST / "SENTINEL_DISCOVERIES_MANIFEST.sha256"
    tsr_p = DIST / "SENTINEL_DISCOVERIES_MANIFEST.sha256.tsr"
    assert man_p.exists(), "Missing SENTINEL_DISCOVERIES_MANIFEST.sha256"
    assert tsr_p.exists() and tsr_p.stat().st_size > 1000, "Missing RFC 3161 .tsr timestamp"
    lines = [ln.strip() for ln in man_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 14
    for ln in lines:
        expected_hex, rel = ln.split("  ", 1)
        p = ROOT / rel
        assert p.exists(), f"Missing sealed artifact: {rel}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected_hex, f"SHA-256 mismatch for {rel}"


def test_lean_48_declarations_zero_classical_choice() -> None:
    ax_p = SUITE / "lean" / "AXIOMS_VERBATIM.txt"
    lines = [ln.strip() for ln in ax_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == 48, f"Expected 48 audited Lean declarations, got {len(lines)}"
    forbidden = ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")
    for ln in lines:
        for bad in forbidden:
            assert bad not in ln, f"Forbidden axiom {bad} in: {ln}"
    # Verify key new discovery theorems are audited
    joined = "\n".join(lines)
    for req in [
        "blockS_and_sigma_invertible",
        "transpose_block_similarity_identity",
        "c4r_first_order_shift_exact",
        "mo298064_universal_every_prime_fails",
        "mo298064_m3_exact_p2_p3",
    ]:
        assert req in joined, f"Missing theorem in AXIOMS_VERBATIM.txt: {req}"


def test_no_private_cvd_exploit_leaked_in_public_repo() -> None:
    leaks = list(SUITE.rglob("*PRIVATE_CVD*"))
    assert len(leaks) == 0, f"SECURITY.md violation: private CVD file present in public repo: {leaks}"


def test_full_catalog_42934_audit_conservation() -> None:
    d = json.loads((SUITE / "data" / "full_catalog_audit_42934.json").read_text(encoding="utf-8"))
    assert d["total_solved_entries"] == 42934
    assert d["total_points"] == 1202593
    assert sum(d["outcomes_count"].values()) == 42934
    assert sum(d["outcomes_points"].values()) == 1202593
    assert d["archive_proof_files_scanned"] == 47836
    assert d["archive_statement_files_scanned"] == 38807
    assert d["confirmed_native_decide_active_code_count"] == 0
    assert d["confirmed_native_decide_comments_only_count"] == 117


def test_reentrant_hopf_and_chord_girth_discovery_dataset() -> None:
    d = json.loads((SUITE / "data" / "digraph_hopf_chord_census.json").read_text(encoding="utf-8"))
    by_k = {row["k"]: row for row in d["single_chord_k4_to_k12"]}
    assert by_k[5]["stabilizing_chords"] == [3]
    assert by_k[8]["destabilizing_chords"] == [4]
    assert by_k[9]["stabilizing_chords"] == [3, 7]
    assert by_k[10]["stabilizing_chords"] == [3]
    assert by_k[12]["destabilizing_chords"] == [4, 8]
    brackets = d["reentrant_hopf_exact_brackets"]
    assert len(brackets) == 5
    for b in brackets:
        assert 0.5 < b["eps_lo_float"] < b["eps_hi_float"] < 1.0
        assert b["unit_n_lhp"] == b["base_n_lhp"] + 2


def test_finite_field_m2_m3_exact_dichotomies() -> None:
    d = json.loads((SUITE / "data" / "finite_field_m2_m3_exact.json").read_text(encoding="utf-8"))
    assert len(d["m2_all_26_primes"]) == 26
    for row in d["m2_all_26_primes"]:
        assert (row["S0_rk1"] + row["S0_rk2"]) + 1 == row["Sa_rk1"] + row["Sa_rk2"]
        assert row["gap_rk1"] < 0 or row["gap_rk2"] < 0
    m3 = {row["p"]: row for row in d["m3_exhaustive_p2_to_p7"]}
    assert m3[2]["gap_rk1"] == -1 and m3[2]["gap_rk2"] == 4 and m3[2]["gap_rk3"] == -4
    for p in (3, 5, 7):
        assert m3[p]["gap_rk1"] == -1
        assert m3[p]["gap_rk2"] == -(p * p)
        assert m3[p]["gap_rk3"] == +(p * p)


def test_legal_hygiene_zero_llc_assertions_in_new_papers() -> None:
    for p in [
        SUITE / "papers" / "digraph-block-laplacian" / "main.tex",
        SUITE / "papers" / "finite-field-trace-rank" / "main.tex",
        SUITE / "paper" / "main.tex",
        SUITE / "outreach" / "RIGHT2SOLVE_SUBMISSION_HUB.md",
        SUITE / "README.md",
    ]:
        txt = p.read_text(encoding="utf-8")
        assert not re.search(r"0thernes\s+LLC", txt, re.I), f"Illegal '0thernes LLC' assertion in {p}"
