#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Automated integrity, axiom-hygiene, zero-LLC, and Running-Table verification tests
for `lts-formalization-engine`.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results" / "verified_proofs.json"
TOP100 = ROOT / "TOP100_CANDIDATES.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def test_top100_table_has_100_unique_candidates() -> None:
    assert TOP100.exists()
    rows = json.loads(TOP100.read_text(encoding="utf-8"))
    assert len(rows) == 100
    ids = [r["id"] for r in rows]
    assert len(set(ids)) == 100
    for idx, r in enumerate(rows, 1):
        assert r["rank"] == idx
        assert r["points"] > 0


def test_all_verified_proofs_pass_lint_guard_and_axiom_hygiene() -> None:
    assert RESULTS.exists()
    rows = json.loads(RESULTS.read_text(encoding="utf-8"))
    assert len(rows) >= 6
    passed = [r for r in rows if r["passed"]]
    assert len(passed) == len(rows), f"Failing proofs: {[r['id'] for r in rows if not r['passed']]}"
    for r in rows:
        assert r["lint_ok"] is True
        assert r["compiles"] is True
        assert r["guard_ok"] is True
        assert r["axioms_ok"] is True
        assert set(r["axioms"]).issubset(ALLOWED_AXIOMS)
        assert "sorryAx" not in r["axioms"]
        assert "Lean.ofReduceBool" not in r["axioms"]
        p = Path(r["file"])
        assert p.exists()
        txt = p.read_text(encoding="utf-8")
        clean = re.sub(r"--[^\n]*", "", txt)
        assert not re.search(r"\bsorry\b|\badmit\b|\bnative_decide\b", clean)


def test_zero_llc_hygiene_across_engine() -> None:
    pat = re.compile(r"0thernes\s+LLC", re.IGNORECASE)
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if any(part in {".git", "__pycache__", ".pytest_cache"} for part in p.parts):
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        assert not pat.search(txt), f"Forbidden LLC entity string in {p}"
