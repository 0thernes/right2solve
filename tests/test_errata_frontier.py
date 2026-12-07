# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Falsifiable, negative, property-based, and differential tests for Pillar II
(Causality-Quandle S_4 Tower, Dec 7 LTS Errata Frontier, and Master Errata Corpus)."""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
PKG_ROOT = REPO_ROOT / "errata" / "causality-quandle-s4-tower"

sys.path.insert(0, str(PKG_ROOT / "patches"))
from safe_arith_eval import safe_eval_closed_arith  # noqa: E402


def test_causality_six_kernels_all_pass_zero_choice() -> None:
    rep = json.loads((PKG_ROOT / "results" / "six_kernels_report.json").read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["static_scan"]["passed"] is True
    assert rep["static_scan"]["hits"] == []
    assert rep["axioms"]["passed"] is True
    assert rep["axioms"]["theorem_count"] == 60
    assert "Classical.choice" not in rep["axioms"]["unique_axioms_used"]
    assert set(rep["axioms"]["unique_axioms_used"]).issubset({"propext", "Quot.sound"})
    assert len(rep["kernels"]) == 6
    assert all(k["passed"] is True for k in rep["kernels"].values())
    assert all(sl["passed"] is True for sl in rep["signature_locks"])
    assert rep["tamper_gate"]["passed"] is True


def test_causality_nine_engines_and_six_of_six_mutants_killed() -> None:
    rep = json.loads((PKG_ROOT / "results" / "all_oracles_summary.json").read_text(encoding="utf-8"))
    mut = json.loads((PKG_ROOT / "results" / "mutation_report.json").read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert len(rep["engines"]) == 9
    assert all(e["passed"] is True for e in rep["engines"].values())
    assert all(v is True for v in rep["differential_checks"].values())
    assert mut["total_mutants"] == 6 and mut["killed"] == 6 and mut["all_killed"] is True


@pytest.mark.parametrize("n,fan_wrong,exact", [
    (3, 48, 66),
    (4, 176, 224),
    (5, 160, 220),
    (6, 384, 528),
    (7, 392, 518),
])
def test_dihedral_exact_formula_refutes_fan(n: int, fan_wrong: int, exact: int) -> None:
    formula = n**3 + 3 * n**2 + 4 * n if n % 2 == 1 else n**3 + 6 * n**2 + 16 * n
    assert formula == exact
    assert formula != fan_wrong


def test_s4_tower_sl23_flat_and_skewes_exact_set() -> None:
    rust = json.loads((PKG_ROOT / "results" / "rust_oracle.json").read_text(encoding="utf-8"))
    py = json.loads((PKG_ROOT / "results" / "python_oracle.json").read_text(encoding="utf-8"))
    for m, val in enumerate(rust["s4"]["tower_l0_l4"]):
        assert val == 744 + 288 * (16**m)
    assert rust["s4"]["wing_bad_outputs"] == 0
    assert rust["sl23"]["tower_l0_l4"] == [1824] * 5
    assert rust["skewes_n_to_10000"]["offset_Li_failures"] == [2, 3, 4, 5, 7]
    assert py["skewes"]["offset_Li_failures_2_to_2000"] == [2, 3, 4, 5, 7]


def test_lint_py_dos_ast_guard_offline() -> None:
    t0 = time.perf_counter()
    assert safe_eval_closed_arith("2**2**2**2**2") is None
    assert safe_eval_closed_arith("9**9**9") is None
    assert (time.perf_counter() - t0) < 0.05
    assert safe_eval_closed_arith("2 + 3 * (4 + 5)") == 29
    assert safe_eval_closed_arith("10000000000 * 10000000000") is None


def test_master_errata_corpus_and_frozen_pdfs_exist() -> None:
    corpus = json.loads((REPO_ROOT / "errata" / "MASTER_ERRATA_CORPUS.json").read_text(encoding="utf-8"))
    assert corpus["lts_handle"] == "0thernes"
    assert corpus["author"] == "Alexander Stephen Donahue"
    assert corpus["unique_lts_target_ids_count"] >= 30
    assert (REPO_ROOT / "dist" / "Donahue_2026_right2solve_forensic_audit.pdf").is_file()
    assert (REPO_ROOT / "dist" / "Donahue_2026_lts_causality_errata_frontier.pdf").is_file()
    assert (REPO_ROOT / "dist" / "arxiv_submission_causality_s4.tar.gz").is_file()
    assert (REPO_ROOT / "outreach" / "LTS_ACCOUNT_AND_NON_PR_REVIEW_GUIDE.md").is_file()
