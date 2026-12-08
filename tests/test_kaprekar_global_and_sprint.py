# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verification tests for KaprekarGlobal (Open Problem 4.2), LTS proof sprint, and Live Scoreboard."""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPRINT_DIR = ROOT / "research" / "lts-proof-sprint"
KAP_DIR = ROOT / "research" / "kaprekar-global-dichotomy"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.S,
)


def test_kaprekar_global_axioms_clean() -> None:
    receipt = KAP_DIR / "results" / "lean_axioms.txt"
    assert receipt.exists(), "Missing KaprekarGlobal lean_axioms.txt receipt"
    text = receipt.read_text(encoding="utf-8")
    matches = list(AXIOM_RE.finditer(text))
    assert len(matches) >= 14, f"Expected >= 14 KaprekarGlobal theorems, found {len(matches)}"
    for m in matches:
        thm = m.group(1)
        axs = [a.strip() for a in (m.group(2) or "").replace("\n", " ").split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        assert not bad, f"Forbidden axioms on {thm}: {bad}"


def test_top100_candidates_unique_and_complete() -> None:
    p = SPRINT_DIR / "TOP100_CANDIDATES.json"
    assert p.exists(), "Missing TOP100_CANDIDATES.json"
    rows = json.loads(p.read_text(encoding="utf-8"))
    assert len(rows) == 100, f"Expected exactly 100 ranked candidates, got {len(rows)}"
    ids = [r["problem_id"] for r in rows]
    assert len(set(ids)) == 100, "Duplicate problem_id in TOP100_CANDIDATES.json"


def test_proof_sprint_table_all_pass_and_axiom_clean() -> None:
    table_json = SPRINT_DIR / "PROOF_SPRINT_TABLE.json"
    table_md = SPRINT_DIR / "PROOF_SPRINT_TABLE.md"
    assert table_json.exists() and table_md.exists(), "Missing PROOF_SPRINT_TABLE artifacts"
    rows = json.loads(table_json.read_text(encoding="utf-8"))
    assert len(rows) >= 12, f"Expected >= 12 compiled sprint proofs, got {len(rows)}"
    for r in rows:
        pid = r["problem_id"]
        assert r["compiles"] is True, f"Sprint proof {pid} failed to compile"
        assert r["returncode"] == 0, f"Non-zero exit code for {pid}"
        assert not r["hygiene_errors"], f"Hygiene errors in {pid}: {r['hygiene_errors']}"
        assert not r["bad_axioms"], f"Forbidden axioms in {pid}: {r['bad_axioms']}"
        assert set(r["axioms_used"]).issubset(ALLOWED_AXIOMS), f"Unexpected axioms in {pid}"
        assert len(r["axiom_reports"]) >= 1, f"No #print axioms output recorded for {pid}"
        assert (ROOT / r["file_path"]).exists(), f"Missing proof file {r['file_path']}"
        assert (ROOT / r["receipt_path"]).exists(), f"Missing receipt file {r['receipt_path']}"


def test_live_scoreboard_matches_disk() -> None:
    sb_json = ROOT / "LIVE_SCOREBOARD.json"
    sb_md = ROOT / "LIVE_SCOREBOARD.md"
    assert sb_json.exists() and sb_md.exists(), "Missing LIVE_SCOREBOARD artifacts"
    sb = json.loads(sb_json.read_text(encoding="utf-8"))
    rows = json.loads((SPRINT_DIR / "PROOF_SPRINT_TABLE.json").read_text(encoding="utf-8"))
    passed = [r for r in rows if r["compiles"]]
    assert sb["verified_local_proof_sprint"]["compiled_clean"] == len(passed)
    assert sb["verified_local_proof_sprint"]["failed"] == 0
    assert sb["live_lts_status"]["othernes_live_oma_issues"] == 43
    assert sb["kaprekar_global_dichotomy"]["theorems"] >= 14
    assert not sb["kaprekar_global_dichotomy"]["forbidden_axioms"]
    assert "0thernes LLC" not in sb_md.read_text(encoding="utf-8")
