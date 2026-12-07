# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Falsifiable verification suite for the Right2Solve Corpus Errata Compendium,
5D Homogeneous Kaprekar Unbounded-Period Dichotomy monograph, 6-kernel/9-stack
`lts-forensic-soundness-frontier` suite, exhaustive 2026-12-07 corpus census,
and official non-PR `review-report.yml` queue."""

from __future__ import annotations

import hashlib
import json
import re
import tarfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
DIST_DIR = REPO_ROOT / "dist"
SUITE_DIR = REPO_ROOT / "suites" / "lts-forensic-soundness-frontier"
SUITE_RES = SUITE_DIR / "results"
AUDIT_DIR = REPO_ROOT / "errata" / "corpus_audit_2026_12_07"
REPORTS_MANIFEST = REPO_ROOT / "errata" / "REVIEW_REPORTS_MANIFEST.json"


def test_forensic_soundness_six_kernels_zero_choice() -> None:
    rep = json.loads((SUITE_RES / "six_kernels_report.json").read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert len(rep["kernels"]) == 6
    assert all(k["pass"] is True for k in rep["kernels"].values())
    va = rep["gates"]["verify_axioms"]
    assert va["pass"] is True
    assert va["audited_theorems"] == 68
    assert va["classical_choice_used"] is False
    assert va["banned_hits"] == []
    assert va["unknown_axioms"] == []
    assert set(va["permitted_axioms"]).issubset({"propext", "Quot.sound"})
    assert rep["gates"]["live_negative_tamper"]["pass"] is True
    assert rep["gates"]["live_negative_tamper"]["rejected_rc"] == 1
    assert rep["stats"]["total_lean_theorems"] == 203
    assert rep["stats"]["kernels_passed"] == 6


def test_forensic_soundness_nine_stacks_and_mutants() -> None:
    poly = json.loads((SUITE_RES / "polyglot_summary.json").read_text(encoding="utf-8"))
    assert poly["all_passed"] is True
    assert all(v["pass"] is True for v in poly["oracles"].values())

    rust = json.loads((SUITE_RES / "rust_oracle.json").read_text(encoding="utf-8"))
    assert rust["max_width_exhausted"] == 35
    assert rust["total_output_candidates_checked"] == 4868562
    assert rust["differential_mismatches"] == 0
    assert rust["a164735_exact_match"] is True
    assert rust["a164736_exact_match"] is True
    assert rust["six_cycles_all_zero"] is True

    zig = json.loads((SUITE_RES / "zig_oracle.json").read_text(encoding="utf-8"))
    assert zig["max_width_exhausted"] == 28
    assert zig["total_output_candidates_checked"] == 1421511
    assert zig["all_passed"] is True

    c_asm = json.loads((SUITE_RES / "c_asm_oracle.json").read_text(encoding="utf-8"))
    assert c_asm["asm_vs_c11_ref_mismatches"] == 0
    assert c_asm["asm_vs_direct_int_mismatches"] == 0
    assert c_asm["mo474314_cut3_separates"] is True

    mut = json.loads((SUITE_RES / "mutation_report.json").read_text(encoding="utf-8"))
    assert mut["baseline_passed"] is True
    assert mut["mutants_total"] == 6
    assert mut["mutants_killed"] == 6
    assert mut["all_killed"] is True

    cpp = json.loads((SUITE_RES / "cpp20_oracle.json").read_text(encoding="utf-8"))
    assert cpp["homogeneous_states_checked"] == 458752
    assert cpp["mass_violations"] == 0
    assert cpp["lyapunov1_u_violations"] == 0
    assert cpp["lyapunov2_min_v1_2u_violations"] == 0
    assert cpp["period_ge4_in_cone_found"] == 0

    eshkol = json.loads((SUITE_RES / "eshkol_oracle.json").read_text(encoding="utf-8"))
    assert eshkol["all_passed"] is True

    qgtl = json.loads((SUITE_RES / "qgtl_companion.json").read_text(encoding="utf-8"))
    assert qgtl["equilateral_isometry_ok"] is True
    assert qgtl["all_passed"] is True

    moonlab = json.loads((SUITE_RES / "moonlab_companion.json").read_text(encoding="utf-8"))
    assert moonlab["cut3_qubits"] == 3
    assert moonlab["uniform_max_err"] < 1e-12

    qrng = json.loads((SUITE_RES / "third_party_companion.json").read_text(encoding="utf-8"))
    assert qrng["mismatches"] == 0
    assert qrng["all_passed"] is True


def test_corpus_audit_2026_12_07_and_review_reports_schema() -> None:
    census = json.loads((AUDIT_DIR / "corpus_census.json").read_text(encoding="utf-8"))
    assert census["corpus_totals"]["proof_files"] == 827
    assert census["corpus_totals"]["statement_files"] == 625
    assert census["corpus_totals"]["reduction_files"] == 121
    assert census["reduction_audit"]["exceeds_950_char_wiki_cutoff"] == 121

    manifest = json.loads(REPORTS_MANIFEST.read_text(encoding="utf-8"))
    assert manifest["author"] == "Alexander Stephen Donahue"
    assert manifest["github_and_lts_handle"] == "0thernes"
    assert manifest["lts_profile_url"] == "https://lefttosolve.com/a/0thernes"
    assert manifest["target_repo"] == "lefttosolve2/open-math-agents"
    assert len(manifest["review_reports"]) == 10
    assert len(manifest["infra_reports"]) == 2

    required_headings = (
        "### Problem or step id",
        "### Finding",
        "### Evidence",
        "### Independence",
    )
    for item in manifest["review_reports"]:
        body_path = REPO_ROOT / item["body_file"]
        assert body_path.is_file(), f"Missing dossier {body_path}"
        txt = body_path.read_text(encoding="utf-8")
        for heading in required_headings:
            assert heading in txt, f"Missing heading {heading!r} in {body_path}"
        assert not re.search(r"0thernes\s+LLC", txt)

    for item in manifest["infra_reports"]:
        body_path = REPO_ROOT / item["body_file"]
        assert body_path.is_file(), f"Missing infra dossier {body_path}"
        txt = body_path.read_text(encoding="utf-8")
        assert "### Problem" in txt and "### Proposed change" in txt
        assert not re.search(r"0thernes\s+LLC", txt)

    assert (REPO_ROOT / "errata" / "ONE_CLICK_REVIEW_QUEUE.md").is_file()


def test_compendium_and_kaprekar_frozen_pdfs_and_arxiv_tarballs() -> None:
    pdf_names = (
        "Donahue_2026_Right2Solve_LTS_Corpus_Errata_Compendium.pdf",
        "Donahue_2026_Homogeneous_Kaprekar_Dichotomy_A164735_A164736.pdf",
    )
    for fn in pdf_names:
        p = DIST_DIR / fn
        assert p.is_file(), f"Missing frozen PDF {p}"
        raw = p.read_bytes()
        assert raw.startswith(b"%PDF-"), f"Invalid PDF header in {p}"
        assert 50_000 < len(raw) < 5_000_000

    tar_specs = {
        "arxiv_errata_compendium.tar.gz": {
            "main.tex",
            "main.bbl",
            "references.bib",
            "figures/fig1_lts_forensic_audit.pdf",
            "figures/fig2_mo474314_collapse.pdf",
        },
        "arxiv_kaprekar_discovery.tar.gz": {
            "main.tex",
            "main.bbl",
            "references.bib",
            "figures/fig3_kaprekar_cycles_and_lyapunov.pdf",
        },
    }
    for fn, expected_members in tar_specs.items():
        tp = DIST_DIR / fn
        assert tp.is_file(), f"Missing arXiv tarball {tp}"
        with tarfile.open(tp, "r:gz") as tf:
            names = set(tf.getnames())
        assert expected_members.issubset(names), f"{fn} missing members: {expected_members - names}"

    manifest_path = DIST_DIR / "COMPENDIUM_MANIFEST.sha256"
    assert manifest_path.is_file()
    assert b"\r\n" not in manifest_path.read_bytes()
    for ln in manifest_path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        expected_hex, rel = ln.split(None, 1)
        actual_hex = hashlib.sha256((REPO_ROOT / rel.strip()).read_bytes()).hexdigest()
        assert actual_hex == expected_hex, f"COMPENDIUM_MANIFEST mismatch for {rel}"
    assert (DIST_DIR / "COMPENDIUM_MANIFEST.sha256.tsr").is_file()
    assert (DIST_DIR / "COMPENDIUM_MANIFEST.sha256.ots").is_file()
