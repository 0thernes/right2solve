# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive pytest falsifiable, Hypothesis property-based, negative, patch,
fixture, checksum self-consistency, differential, and Build Standard v1.2.0 schema
test suite for `lts-epistemic-collapse-frontier`.
"""
from __future__ import annotations

import fractions
import hashlib
import json
import math
import pathlib
import re
import shutil
import subprocess
import tempfile

import jsonschema
import yaml
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = pathlib.Path(__file__).resolve().parent.parent


def _sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _git_exe() -> str:
    win_git = pathlib.Path(r"C:\Program Files\Git\cmd\git.exe")
    return str(win_git) if win_git.exists() else "git"


def test_all_32_frozen_fixtures_match_sha256():
    snap = json.loads((ROOT / "data" / "lts_2026_12_07_snapshot" / "lts_forensic_snapshot.json").read_text(encoding="utf-8"))
    fixtures = snap["frozen_fixtures"]
    assert len(fixtures) == 32
    for entry in fixtures:
        fp = ROOT / entry["file"]
        assert fp.exists(), f"Missing frozen fixture {entry['file']}"
        assert _sha256(fp) == entry["sha256"], f"SHA-256 mismatch on {entry['file']}"


def test_ledger_42934_exact_conservation():
    snap = json.loads((ROOT / "data" / "lts_2026_12_07_snapshot" / "lts_forensic_snapshot.json").read_text(encoding="utf-8"))
    lc = snap["ledger_42934_conservation"]
    assert sum(lc["outcomes_count"].values()) == lc["total_rows"] == 42934
    assert sum(lc["outcomes_points"].values()) == lc["total_points"] == 1202593
    assert lc["total_points"] - lc["outcomes_points"]["open"] == lc["non_confirmed_open_points"] == 1062627
    assert round(100.0 * lc["non_confirmed_open_points"] / lc["total_points"], 2) == lc["non_confirmed_open_pct"] == 88.36


def test_six_lean_kernels_and_zero_classical_choice():
    rep = json.loads((ROOT / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
    assert rep["all_six_kernels_passed"] is True
    assert len(rep["kernels"]) == 6
    for kname, kval in rep["kernels"].items():
        assert kval["ok"] is True and kval["rc"] == 0, f"Kernel {kname} failed"
    ax = rep["axiom_audit"]
    assert ax["theorems_audited"] == 38
    assert ax["classical_choice_count"] == 0
    assert ax["sorry_ax_count"] == 0
    assert ax["zero_axiom_count"] == 7
    assert rep["signature_parity"]["challenge_theorems_matched"] == 11
    assert rep["signature_parity"]["palomar_theorems_matched"] == 1
    assert rep["negative_tamper_gates"]["all_rejected"] is True
    assert len(rep["negative_tamper_gates"]["cases"]) == 3


def test_nine_polyglot_quantum_stacks_unanimous_consensus():
    rep = json.loads((ROOT / "results" / "polyglot_stack_report.json").read_text(encoding="utf-8"))
    assert rep["all_engines_passed"] is True
    assert len(rep["engines"]) == 9
    for ename, eval_ in rep["engines"].items():
        assert eval_["pass"] is True, f"Engine {ename} failed"
    dc = rep["differential_consensus"]
    assert dc["unanimous_match"] is True
    assert dc["shared_fnv1a64_digest"] == "898c7cd80bcb3456"
    assert rep["engines"]["3_iso_c11_ubsan_mutation"]["ubsan_pass"] is True
    assert rep["engines"]["3_iso_c11_ubsan_mutation"]["mutation_suite"]["mutants_killed"] == 6
    assert rep["engines"]["9_qrng_c11"]["bit_exact_moonlab_match"] is True


def test_paper_zero_overfull_and_clean_room_arxiv():
    rep = json.loads((ROOT / "results" / "paper_build_report.json").read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["overfull_hbox_count"] == 0
    assert rep["max_overfull_pt"] == 0.0
    assert rep["undefined_refs_or_citations"] == []
    assert rep["arxiv_clean_room_compile_ok"] is True
    assert (ROOT / rep["pdf_path"]).exists()
    assert (ROOT / rep["arxiv_tarball"]).exists()


def test_live_patch_01_fixes_703e2bea_lint_char_literal_bug():
    """Apply outreach/patches/01_lint_char_literal.patch functionally to frozen tools_lint_703e2bea.py
    and prove BOTH: (a) live 703e2bea strip_comments FAILS on `def c := '\"' -- comment`, AND
    (b) the patched strip_comments SUCCEEDS on both `def c := '\"' -- comment` and prime identifier `def x' := 1`.
    """
    lint_src = (ROOT / "data" / "lts_2026_12_07_snapshot" / "tools_lint_703e2bea.py").read_text(encoding="utf-8")
    m = re.search(r"(def strip_comments\(s\):.*?\n    return \"\".join\(res\)\n)", lint_src, re.DOTALL)
    assert m, "strip_comments not found in frozen tools_lint_703e2bea.py"
    buggy_fn_src = m.group(1)

    ns_buggy: dict = {"errors": []}
    exec(buggy_fn_src, ns_buggy)  # noqa: S102 - audited frozen 703e2bea strip_comments test
    witness = "def c := '\"' -- comment\ndef y := 1\n"
    ns_buggy["strip_comments"](witness)
    assert any("unterminated string literal" in e for e in ns_buggy["errors"]), "Expected live 703e2bea bug!"

    patch_txt = (ROOT / "outreach" / "patches" / "01_lint_char_literal.patch").read_text(encoding="utf-8")
    added_lines = [line[1:] for line in patch_txt.splitlines() if line.startswith("+") and not line.startswith("+++")]
    anchor = '        if depth == 0 and s[i] == \'"\':'
    assert anchor in buggy_fn_src
    patched_fn_src = buggy_fn_src.replace(anchor, "\n".join(added_lines) + "\n" + anchor, 1)

    ns_patched: dict = {"errors": []}
    exec(patched_fn_src, ns_patched)  # noqa: S102 - audited patched 703e2bea strip_comments test
    stripped = ns_patched["strip_comments"](witness)
    assert ns_patched["errors"] == [], f"Patched scanner errored: {ns_patched['errors']}"
    assert "-- comment" not in stripped
    assert "def y := 1" in stripped

    ns_prime: dict = {"errors": []}
    exec(patched_fn_src, ns_prime)  # noqa: S102 - audited prime-identifier regression test
    stripped_prime = ns_prime["strip_comments"]("def x' := 1\ndef y' := \"ok\" -- tail\n")
    assert ns_prime["errors"] == []
    assert "def x' := 1" in stripped_prime and "-- tail" not in stripped_prime


def test_all_three_outreach_patches_git_apply_cleanly():
    """Regression test: every unified diff in outreach/patches/ MUST pass `git apply --check`
    directly against its SHA-256 frozen `703e2bea` upstream file.
    """
    snap = ROOT / "data" / "lts_2026_12_07_snapshot"
    patches_dir = ROOT / "outreach" / "patches"
    cases = [
        ("01_lint_char_literal.patch", snap / "tools_lint_703e2bea.py", "tools/lint.py"),
        ("02_arxiv_2609_27384_regularity.patch", snap / "fixtures" / "arxiv-2609.27384.statement.lean", "statements/arxiv-2609.27384.lean"),
        ("03_review_vote_supermajority.patch", snap / "tools_review_vote_703e2bea.py", "tools/review_vote.py"),
    ]
    git = _git_exe()
    for pname, src, rel in cases:
        with tempfile.TemporaryDirectory() as td:
            dst = pathlib.Path(td) / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            proc = subprocess.run([git, "apply", "--check", str(patches_dir / pname)], check=False, cwd=td, capture_output=True, text=True)
            assert proc.returncode == 0, f"{pname} failed git apply --check: {proc.stderr}"


@settings(max_examples=200, derandomize=True)
@given(
    n_val=st.integers(min_value=0, max_value=20),
    extra=st.integers(min_value=2, max_value=40),
)
def test_property_link4_hypergeometric_universal_refutation_and_repaired_peak(n_val: int, extra: int):
    """Property-based verification (Hypothesis) of Link 4 exact |L(N + 1/2, i, j)|:
    For all admissible (N, i) with i >= 2N + 2, Vazquez et al.'s claimed peak j* = (i - 1 + N) // 2
    is STRICTLY beaten by j* + 1, and j_max = (i + 1 + N) // 2 is the strict unique global peak over 0 <= j <= i.
    """
    i_val = 2 * n_val + extra
    j_star = (i_val - 1 + n_val) // 2
    j_max = (i_val + 1 + n_val) // 2
    assert j_max == j_star + 1

    def abs_l(j: int) -> fractions.Fraction:
        num = math.comb(i_val, j)
        den = 1
        for k in range(j):
            num *= 2 * i_val - 2 * k + 2 * n_val + 1
            den *= abs(2 * k + 1 - 2 * n_val)
        return fractions.Fraction(num, den)

    vals = [abs_l(j) for j in range(i_val + 1)]
    assert vals[j_star + 1] > vals[j_star]
    peak = vals[j_max]
    for j in range(i_val + 1):
        if j == j_max:
            continue
        assert vals[j] < peak


@settings(max_examples=200, derandomize=True)
@given(
    confirms=st.integers(min_value=0, max_value=500),
    objections=st.integers(min_value=0, max_value=100),
    min_confirms=st.integers(min_value=1, max_value=10),
)
def test_property_link5_repaired_supermajority_vs_single_veto(confirms: int, objections: int, min_confirms: int):
    """Property-based verification (Hypothesis) of Link 5 governance repair."""
    old_pass = (confirms >= min_confirms) and (objections == 0)
    repaired_pass = (confirms >= min_confirms) and (objections == 0 or confirms >= 3 * objections)
    if old_pass:
        assert repaired_pass
    if objections == 1 and confirms >= max(min_confirms, 3):
        assert not old_pass
        assert repaired_pass


def test_repo_yaml_validates_against_build_standard_v1_2_0_schema():
    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    manifest = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    jsonschema.validate(instance=manifest, schema=schema)
    assert len(manifest["items"]) == 90


def test_checksums_manifest_self_consistent_and_lf_only():
    """Verify data/MANIFEST.sha256 and CHECKSUMS.sha256 exist, contain zero CRLF bytes,
    and every listed SHA-256 matches the live file on disk.
    """
    for rel_manifest in ("data/MANIFEST.sha256", "CHECKSUMS.sha256"):
        mp = ROOT / rel_manifest
        assert mp.exists(), f"Missing manifest {rel_manifest}"
        raw = mp.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {rel_manifest}"
        lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
        assert len(lines) > 0
        for ln in lines:
            expected_hex, rel_path = ln.split("  ", 1)
            fp = ROOT / rel_path
            assert fp.exists(), f"{rel_manifest} references missing file {rel_path}"
            assert _sha256(fp) == expected_hex, f"SHA-256 mismatch for {rel_path} in {rel_manifest}"


def test_legal_hygiene_and_rule_r4_compliance():
    for forbidden in [
        ".github/dependabot.yml",
        ".github/dependabot.yaml",
        "renovate.json",
        ".github/pull_request_template.md",
        ".github/copilot-instructions.md",
    ]:
        assert not (ROOT / forbidden).exists(), f"Rule R4 violation: {forbidden}"

    for rel in [
        "README.md",
        "CLAIMS.md",
        "LIMITATIONS.md",
        "NOTICE",
        "CITATION.cff",
        ".zenodo.json",
        "codemeta.json",
        "paper/main.tex",
        "data/right2solve_errata_feed.json",
    ]:
        txt = (ROOT / rel).read_text(encoding="utf-8")
        assert "0thernes LLC" not in txt, f"Forbidden '0thernes LLC' found in {rel}"
        assert "CCNY 4.0" not in txt, f"Typo 'CCNY 4.0' found in {rel}"


def test_right2solve_errata_feed_completeness():
    feed = json.loads((ROOT / "data" / "right2solve_errata_feed.json").read_text(encoding="utf-8"))
    assert len(feed["errata_entries"]) == 7
    r7_classes = {"bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"}
    for e in feed["errata_entries"]:
        assert e["rule_r7_class"] in r7_classes
        assert (ROOT / e["lean_module"]).exists()
