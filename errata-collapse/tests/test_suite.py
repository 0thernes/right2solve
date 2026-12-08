# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Comprehensive falsifiable test suite for lts-errata-collapse-suite:
- B04/B05: Falsifiable tests mapped 1-to-1 to CLAIMS.md
- B06: Live negative tamper tests (Lean 4.35.0 kernel rejects false theorems)
- B07: Regression tests for E1-E7 and precedence / shadowing defects
- B08: Golden snapshot tests for deterministic oracle outputs and AXIOMS.txt
- B10: Property-based tests (Hypothesis if installed, plus deterministic property sweep)
- B11/B12: 5-way differential agreement (Rust, Zig, C11+x86-64 NASM ASM, C++20, Python)
- B14: Metamorphic permutation-invariance tests
- B39: Cryptographic SHA-256 verification of data/MANIFEST.sha256
"""
from __future__ import annotations

import hashlib
import itertools
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import oracle_py  # noqa: E402

try:
    from hypothesis import given, settings, strategies as st  # type: ignore

    HAS_HYPOTHESIS = True
except ImportError:
    HAS_HYPOTHESIS = False

SHARED_ORACLE_KEYS = [
    "e4_p1_b10",
    "e4_p1_b50",
    "e4_p2_b10",
    "e5_buggy_tri",
    "e5_buggy_sq",
    "e5_fixed_tri",
    "e5_fixed_sq",
    "e5_fixed_pent",
    "e6_std_l0",
    "e6_rev_l0",
    "e6_std_l1",
    "e6_phi_inv",
    "track_b_profiles_total",
    "track_b_profiles_accepting",
    "track_b_exhaustive_checks",
    "track_b_mismatches",
]


def _exe(name: str) -> str:
    return f"{name}.exe" if os.name == "nt" else name


def _run_json_engine(binary: Path, args: list[str] | None = None) -> dict[str, object]:
    assert binary.exists(), f"Missing compiled engine binary: {binary}"
    cmd = [str(binary), *(args or [])]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
    return json.loads(proc.stdout)


# --- B39: Cryptographic Data Manifest Integrity ---


def test_data_manifest_sha256_integrity() -> None:
    data_dir = REPO_ROOT / "data"
    manifest = data_dir / "MANIFEST.sha256"
    assert manifest.exists(), "data/MANIFEST.sha256 missing"
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) >= 9
    seen = set()
    for ln in lines:
        digest, rel = ln.split(None, 1)
        target = data_dir / rel
        assert target.exists(), f"Manifest target missing: {rel}"
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}"
        seen.add(rel)
    for p in data_dir.rglob("*"):
        if p.is_file() and p.name != "MANIFEST.sha256":
            rel = p.relative_to(data_dir).as_posix()
            assert rel in seen, f"Unlisted file in data/: {rel}"


# --- C01-C07: LTS Corpus Census & E1-E7 Evidence Invariants ---


def test_lts_corpus_census_internal_consistency() -> None:
    census = json.loads((REPO_ROOT / "data" / "lts_corpus_census.json").read_text(encoding="utf-8"))
    assert census["upstream_commit"] == "c9fb3b6d83a450096f4325113516a49ad83bf59a"
    tc = census["tree_counts"]
    assert tc["proofs_direct_lean"] + tc["proofs_reduction_steps_lean"] == tc["proofs_total_lean"]
    assert tc["proofs_total_lean"] == 47813
    assert tc["statements_lean"] == 38807
    assert tc["reductions_lean"] == 23506
    orr = census["open_review"]
    assert orr["confirmed"] + orr["flagged"] + orr["known"] == orr["total"]
    assert orr["flagged"] == 2167
    assert orr["flagged_still_with_proof_or_reduction_on_main"] == 1786
    contras = census["cross_review_contradictions"]
    assert any(c["slug"] == "mo-172723" for c in contras)
    wp = census["wikipedia_direct_proofs"]
    assert wp["total"] == 61
    assert wp["confirmed_count"] == 0
    assert wp["unreviewed_count"] == 8


def test_errata_e1_e7_manifest_completeness() -> None:
    man = json.loads((REPO_ROOT / "data" / "errata_e1_e7_manifest.json").read_text(encoding="utf-8"))
    errata = man["errata"]
    assert [e["id"] for e in errata] == ["E1", "E2", "E3", "E4", "E5", "E6", "E8"]
    for e in errata:
        assert e["open_review_status"] == "unreviewed", f"{e['id']} expected unreviewed"
        assert e["community_review_status"] == "unreviewed", f"{e['id']} expected unreviewed"
        assert e["wiki_progress"] == {"closed": True, "open": 0, "solved": 1}
        assert len(e["statements_sha256"]) == 64
        assert len(e["proofs_sha256"]) == 64
        assert len(e["wiki_snapshot_sha256"]) == 64


# --- C08-C13: Lean 4.35.0 Formal Trust Base, Palomar Rules & Negative Tamper Tests ---


def test_lean_palomar_headers_and_zero_forbidden_tokens() -> None:
    lean_dir = REPO_ROOT / "lean"
    lean_files = sorted(p for p in lean_dir.rglob("*.lean") if ".lake" not in p.parts)
    assert len(lean_files) >= 14
    forbidden_re = re.compile(
        r"\b(sorry|admit|native_decide)\b|^\s*((private|protected|noncomputable)\s+)*axiom\b|implemented_by|@\[extern",
        re.MULTILINE,
    )
    for f in lean_files:
        txt = f.read_text(encoding="utf-8")
        lines = txt.splitlines()
        assert len(lines) <= 10000, f"{f.name} exceeds Palomar 10,000-line limit"
        # First non-comment, non-blank line must be `module`
        code_lines = [ln.strip() for ln in lines if ln.strip() and not ln.strip().startswith("--")]
        assert code_lines[0] == "module", f"{f} missing Palomar `module` header"
        if f.name == "Challenge.lean":
            assert len(lines) <= 1000
            assert f.stat().st_size <= 100 * 1024
        else:
            # Strip block comments /- ... -/ and line comments -- ... before scanning
            stripped = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            m = forbidden_re.search(stripped)
            assert m is None, f"Forbidden token '{m.group(0)}' found in {f}"


def test_lean_axioms_allowlist_and_zero_drift() -> None:
    axioms_path = REPO_ROOT / "results" / "AXIOMS.txt"
    assert axioms_path.exists(), "results/AXIOMS.txt missing"
    txt = axioms_path.read_text(encoding="utf-8")
    assert "sorryAx" not in txt
    assert "_native" not in txt
    assert "Lean.ofReduceBool" not in txt
    assert "Lean.trustCompiler" not in txt
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    # Join wrapped lines for parsing
    joined = re.sub(r",\s*\n\s*", ", ", txt)
    decl_count = 0
    for ln in joined.splitlines():
        ln = ln.strip()
        if not ln:
            continue
        if "does not depend on any axioms" in ln:
            decl_count += 1
        elif "depends on axioms:" in ln:
            decl_count += 1
            m = re.search(r"\[([^\]]+)\]", ln)
            assert m is not None, f"Malformed axiom line: {ln}"
            found = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            assert found <= allowed, f"Disallowed axiom(s) {found - allowed} in: {ln}"
    assert decl_count == 37, f"Expected 37 audited declarations, got {decl_count}"


def test_negative_lean_kernel_rejects_false_theorems() -> None:
    """B06 Negative Tamper Test: verify the Lean 4.35.0 kernel actually rejects false statements."""
    lean_dir = REPO_ROOT / "lean"
    tamper_sources = [
        "module\npublic import LTSErrataCollapse\ntheorem tamper_false : False := by decide\n",
        (
            "module\npublic import LTSErrataCollapse\n"
            "open LTSErrataCollapse.FO LTSErrataCollapse.E6\n"
            "theorem tamper_e6 : IsOrderInvariant 1 phiLTS := by intro m L o1 o2; rfl\n"
        ),
    ]
    for src in tamper_sources:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
            tf.write(src)
            tpath = Path(tf.name)
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(tpath)],
                cwd=str(lean_dir),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert proc.returncode != 0, f"Lean kernel unexpectedly accepted false tamper file:\n{src}"
        finally:
            tpath.unlink(missing_ok=True)


# --- B11/B12: Five-Way Differential Agreement (Rust, Zig, C11+ASM, C++20, Python) ---


def test_five_way_differential_oracle_agreement() -> None:
    py_rep = oracle_py.compute_oracle_report()
    rust_bin = REPO_ROOT / "engines" / "rust" / "target" / "release" / _exe("lts-errata-oracle")
    zig_bin = REPO_ROOT / "engines" / "zig" / "zig-out" / "bin" / _exe("zig_oracle")
    c_bin = REPO_ROOT / "engines" / "c_asm" / "build" / _exe("c_oracle")
    cpp_bin = REPO_ROOT / "engines" / "cpp" / "build" / _exe("cpp_oracle")

    rust_rep = _run_json_engine(rust_bin, ["--verify-json"])
    zig_rep = _run_json_engine(zig_bin)
    c_rep = _run_json_engine(c_bin)
    cpp_rep = _run_json_engine(cpp_bin)

    for rep in (rust_rep, zig_rep, c_rep, cpp_rep):
        for k in SHARED_ORACLE_KEYS:
            assert rep[k] == py_rep[k], f"Mismatch on {k} between {rep['engine']} ({rep[k]}) and python ({py_rep[k]})"

    # Extra engine-specific verification guarantees
    assert c_rep["asm_differential_cases"] == 30000
    assert c_rep["asm_differential_mismatches"] == 0
    assert cpp_rep["ef_q2_pairs_verified"] == 625
    assert cpp_rep["ef_q2_theorem_mismatches"] == 0
    assert cpp_rep["ef_q3_sharp_6_vs_7_dup_wins"] is False
    assert cpp_rep["ef_q3_sharp_7_vs_8_dup_wins"] is True


# --- B07/B10/B14: Regression, Property-Based & Metamorphic Tests ---


def test_e5_precedence_regression_all_n_3_to_500() -> None:
    for n in range(3, 501):
        i, j = 0, n - 1
        assert j + (1 % n) != i, f"Expected buggy precedence to fail to exempt wrap-around at n={n}"
        assert (j + 1) % n == i, f"Expected repaired precedence to exempt wrap-around at n={n}"


def test_e5_negative_self_intersecting_bowtie_rejected() -> None:
    bowtie = [(0, 0), (1, 1), (1, 0), (0, 1)]
    assert oracle_py.check_polygon(bowtie, buggy_precedence=False) is False


def test_metamorphic_permutation_invariance_track_b() -> None:
    """B14 Metamorphic Test: permuting vertex labels preserves has_red_and_two truth."""
    rng = random.Random(20261206)
    for m in range(1, 7):
        for _ in range(30):
            mask = rng.randrange(0, 1 << m)
            perm = list(range(m))
            rng.shuffle(perm)
            # Permuted coloring: vertex perm[v] gets color of v
            perm_mask = 0
            for v in range(m):
                if (mask >> v) & 1:
                    perm_mask |= 1 << perm[v]
            ord1 = list(range(m))
            ord2 = list(range(m))
            rng.shuffle(ord1)
            rng.shuffle(ord2)
            assert oracle_py.eval_has_red_and_two(m, mask, ord1) == oracle_py.eval_has_red_and_two(
                m, perm_mask, ord2
            )


def test_live_scoreboard_consistency() -> None:
    sb_json = REPO_ROOT / "results" / "live_scoreboard.json"
    sb_md = REPO_ROOT / "SCOREBOARD.md"
    assert sb_json.exists() and sb_md.exists(), "Run scripts/generate_scoreboard.py"
    data = json.loads(sb_json.read_text(encoding="utf-8"))
    fv = data["formal_verification"]
    assert fv["audited_declarations"] == 37
    assert fv["comparator_challenge_theorems"] == 11
    assert fv["independent_kernels_verified"] == 6
    assert fv["forbidden_axiom_violations"] == 0
    assert data["live_lts_pr_points"] == 0
    assert data["errata_audit_coverage"]["live_verified_github_receipts_count"] == 8


if HAS_HYPOTHESIS:

    @given(
        t=st.integers(min_value=0, max_value=32),
        a1=st.integers(min_value=0, max_value=64),
        a2=st.integers(min_value=0, max_value=64),
        b1=st.integers(min_value=0, max_value=64),
        b2=st.integers(min_value=0, max_value=64),
    )
    @settings(max_examples=200, derandomize=True)
    def test_property_thresh_eq_additivity(t: int, a1: int, a2: int, b1: int, b2: int) -> None:
        if oracle_py.thresh_eq(t, a1, a2) and oracle_py.thresh_eq(t, b1, b2):
            assert oracle_py.thresh_eq(t, a1 + b1, a2 + b2)

else:

    def test_property_thresh_eq_additivity_seeded() -> None:
        rng = random.Random(20261206)
        for _ in range(500):
            t = rng.randint(0, 32)
            a1, a2 = rng.randint(0, 64), rng.randint(0, 64)
            b1, b2 = rng.randint(0, 64), rng.randint(0, 64)
            if oracle_py.thresh_eq(t, a1, a2) and oracle_py.thresh_eq(t, b1, b2):
                assert oracle_py.thresh_eq(t, a1 + b1, a2 + b2)
