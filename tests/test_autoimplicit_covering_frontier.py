#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verification test suite for Wave-6 `autoimplicit-covering-frontier` & right2solve v1.3.0."""

from __future__ import annotations

import hashlib
import json
import re
import tarfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SUITE_DIR = REPO_ROOT / "research" / "autoimplicit-covering-frontier"
DIST_DIR = REPO_ROOT / "dist"
DATA_DIR = REPO_ROOT / "data"


def test_six_kernel_lean_receipt_and_zero_classical_choice() -> None:
    report = json.loads((SUITE_DIR / "results" / "six_kernel_report.json").read_text(encoding="utf-8"))
    assert report["overall_pass"] is True
    assert report["toolchain"] == "leanprover/lean4:v4.35.0"
    assert report["stats"]["six_kernels_all_pass"] is True
    assert report["stats"]["total_zero_mathlib_theorems"] >= 100

    for k in (
        "lean_reference_wfail",
        "leanchecker_fresh",
        "leanchecker_paranoid_fresh",
        "con_leche_verified",
        "con_ron_verified",
        "nanoda_bin",
    ):
        assert report["kernels"][k]["pass"] is True, f"Kernel {k} did not pass"

    gates = report["gates"]
    assert gates["static_forbidden_token_scan"]["pass"] is True
    assert gates["static_forbidden_token_scan"]["hits"] == []
    assert gates["verify_axioms"]["pass"] is True
    assert gates["verify_axioms"]["banned_hits"] == []
    assert gates["verify_axioms"]["audited_theorems"] == 51
    assert gates["verify_axioms"]["zero_classical_choice_theorems"] == 51
    assert gates["verify_axioms"]["zero_axiom_theorems"] == 12
    assert gates["statement_fidelity"]["pass"] is True
    assert gates["statement_fidelity"]["palomar_count"] == 5
    assert gates["statement_fidelity"]["challenge_count"] == 5
    assert gates["live_negative_tamper"]["pass"] is True
    assert gates["live_negative_tamper"]["rejected_rc"] != 0

    axioms_txt = (SUITE_DIR / "lean" / "AXIOMS_VERBATIM.txt").read_text(encoding="utf-8")
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in axioms_txt


def test_six_engine_polyglot_parity_and_six_mutant_kills() -> None:
    report = json.loads((SUITE_DIR / "results" / "polyglot_oracle_report.json").read_text(encoding="utf-8"))
    assert report["overall_pass"] is True
    assert report["six_engines_bit_exact"] is True
    digest = report["reference_digest_fnv1a64"]
    assert re.fullmatch(r"[0-9a-f]{16}", digest)
    assert digest == "4c49cf42db05fd20"

    for eng in ("python", "c11", "cpp20", "zig", "rust_safe", "x86_64_nasm_asm"):
        assert report["engines"][eng]["pass"] is True
        assert report["engines"][eng]["digest_fnv1a64"] == digest

    assert report["mutations_killed"] == 6
    assert report["mutations_total"] == 6
    assert all(m["killed"] is True for m in report["mutations"])

    ws = report["workload_summary"]
    assert ws["erdos689"]["E3"] == 30 and ws["erdos689"]["W3"] == 1
    assert ws["erdos689"]["E4"] == 232 and ws["erdos689"]["W4"] == 15
    assert ws["erdos689"]["E5"] == 2692 and ws["erdos689"]["W5"] == 235
    assert ws["erdos689"]["E6"] == 36444 and ws["erdos689"]["W6"] == 3917
    assert ws["erdos689"]["max_bare_uncond"] == 136
    assert ws["erdos689"]["max_p3_uncond"] == 166
    assert ws["erdos689"]["max_p4_fail"] == 210
    assert ws["erdos689"]["max_p5_uncond"] == 232
    assert ws["erdos689"]["max_p6_uncond"] == 271
    assert ws["erdos689"]["max_p6_fail"] == 280

    assert ws["erdos222"]["s2_count"] == 24029
    assert ws["erdos222"]["record_count"] == 15
    assert ws["erdos222"]["bambah_chowla_all_pass"] is True
    assert ws["erdos222"]["records"][-1] == [52393, 52418, 25]

    assert ws["bilinear"]["strassen_coords"] == 64
    assert ws["bilinear"]["strassen_mismatches"] == 0
    assert ws["bilinear"]["laderman_coords"] == 729
    assert ws["bilinear"]["laderman_mismatches"] == 0


def test_frozen_wave6_pdf_arxiv_bundle_and_43_issue_errata_ledger() -> None:
    pdf_path = DIST_DIR / "Donahue_2026_lts_autoimplicit_and_covering_frontier.pdf"
    tar_path = DIST_DIR / "arxiv_submission_autoimplicit_covering.tar.gz"
    assert pdf_path.is_file() and pdf_path.stat().st_size > 150_000
    assert pdf_path.read_bytes()[:4] == b"%PDF"
    assert tar_path.is_file() and tar_path.stat().st_size > 30_000

    with tarfile.open(tar_path, "r:gz") as tf:
        names = set(tf.getnames())
    assert {"main.tex", "references.bib", "main.bbl"}.issubset(names)
    assert "figures/fig1_erdos689_primorial_staircase.pdf" in names
    assert "figures/fig2_erdos222_record_gaps.pdf" in names
    assert "figures/fig3_live_census_and_wave6.pdf" in names

    errata = json.loads((DATA_DIR / "lts_errata.json").read_text(encoding="utf-8"))
    assert errata["summary"]["total_issues"] == 43
    assert errata["summary"]["review_reports"] == 34
    assert errata["summary"]["infra_reports"] == 9
    assert errata["summary"]["pull_requests_submitted"] == 0
    assert errata["summary"]["frozen_monographs"] == 16
    assert len(errata["issues"]) == 43
    assert len(errata["monographs"]) == 16

    issue_nums = {i["number"] for i in errata["issues"]}
    for wave6_num in (224859, 224860, 224865, 224868, 224874, 224878):
        assert wave6_num in issue_nums

    for mono in errata["monographs"]:
        p = DIST_DIR / mono["filename"]
        assert p.is_file(), f"Missing frozen monograph {mono['filename']}"
        raw = p.read_bytes()
        assert len(raw) == mono["bytes"]
        assert hashlib.sha256(raw).hexdigest() == mono["sha256"]


def test_legal_hygiene_no_llc_in_wave6_suite() -> None:
    for p in SUITE_DIR.rglob("*"):
        if not p.is_file() or ".lake" in p.parts:
            continue
        if p.suffix.lower() in {".pdf", ".png", ".gz", ".tsr", ".olean", ".ilean"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert not re.search(r"0thernes\s+LLC", txt), f"Forbidden LLC string in {p}"
