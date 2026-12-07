# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Integration tests for `research/epistemic-collapse-frontier/` and Wave-2 live LTS audit."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ECF_ROOT = REPO_ROOT / "research" / "epistemic-collapse-frontier"


def _sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def test_epistemic_collapse_six_kernels_and_link6_zero_choice() -> None:
    rep = json.loads((ECF_ROOT / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
    assert rep["all_six_kernels_passed"] is True
    assert len(rep["kernels"]) == 6
    assert rep["axiom_audit"]["theorems_audited"] == 38
    assert rep["axiom_audit"]["classical_choice_count"] == 0
    assert rep["axiom_audit"]["sorry_ax_count"] == 0
    assert rep["negative_tamper_gates"]["all_rejected"] is True

    l6 = json.loads((ECF_ROOT / "data" / "verification" / "wave2_link6_kernel_report.json").read_text(encoding="utf-8"))
    assert l6["lake_build_wfail_rc"] == 0
    assert l6["leanchecker_fresh_rc"] == 0
    assert l6["theorems_audited"] == 8
    assert l6["classical_choice_count"] == 0
    assert l6["sorry_ax_count"] == 0


def test_epistemic_collapse_nine_stacks_and_frozen_pdfs() -> None:
    poly = json.loads((ECF_ROOT / "results" / "polyglot_stack_report.json").read_text(encoding="utf-8"))
    assert poly["all_engines_passed"] is True
    assert len(poly["engines"]) == 9
    assert poly["differential_consensus"]["unanimous_match"] is True
    assert poly["differential_consensus"]["shared_fnv1a64_digest"] == "898c7cd80bcb3456"

    pdf_dist = REPO_ROOT / "dist" / "Donahue_2026_lts_epistemic_collapse_frontier.pdf"
    pdf_src = ECF_ROOT / "dist" / "Donahue_2026_lts_epistemic_collapse_frontier.pdf"
    tgz_dist = REPO_ROOT / "dist" / "arxiv_submission_epistemic_collapse.tar.gz"
    assert pdf_dist.is_file() and tgz_dist.is_file()
    assert _sha256(pdf_dist) == _sha256(pdf_src)


def test_epistemic_collapse_wave2_frozen_fixtures_and_corpus_count() -> None:
    w2 = json.loads(
        (ECF_ROOT / "data" / "lts_2026_12_07_wave2_snapshot" / "wave2_48940_ledger_summary.json").read_text(encoding="utf-8")
    )
    assert w2["live_api_solved_rows"] == 48940
    assert w2["live_api_solved_points"] == 1379079
    assert w2["wave2_total_points"] == 442
    assert len(w2["wave2_targets"]) == 6
    for entry in w2["wave2_targets"]:
        fp = ECF_ROOT / entry["statement_file"]
        assert fp.is_file()
        assert _sha256(fp) == entry["statement_sha256"]

    corpus = json.loads((REPO_ROOT / "errata" / "MASTER_ERRATA_CORPUS.json").read_text(encoding="utf-8"))
    assert corpus["unique_lts_target_ids_count"] >= 45
    assert "itp-broadcast-channel" in corpus["unique_lts_target_ids"]
    assert "arxiv-2502.07031" in corpus["unique_lts_target_ids"]
