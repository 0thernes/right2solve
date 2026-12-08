# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""The findings registry, generated tables, and README numbers stay in lockstep."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_generated_records_match_registry() -> None:
    before = {
        name: (ROOT / name).read_text(encoding="utf-8")
        for name in ("findings.json", "findings.csv", "FINDINGS.md")
    }
    subprocess.run([sys.executable, "scripts/build_findings.py"], cwd=ROOT, check=True)
    for name, text in before.items():
        assert (ROOT / name).read_text(encoding="utf-8") == text
    payload = json.loads((ROOT / "findings.json").read_text(encoding="utf-8"))
    counts = payload["counts"]
    assert counts["total"] == len(payload["findings"])
    assert counts["lts_ready"] == 0
    assert sum(counts["by_kind"].values()) == counts["total"]
    assert sum(counts["by_status"].values()) == counts["total"]
    assert all(row["lts_ready"] is False for row in payload["findings"])
    ready_ids = [row["lts_id"] for row in payload["findings"] if row["prepare_drop_in"]]
    assert ready_ids == ["oeis-a357127", "oeis-a298076"]
    drop = (ROOT / "lts-compat" / "proofs" / "oeis-a357127.lean").read_text(encoding="utf-8")
    assert "import OMAStatements.S_oeis_a357127" in drop
    assert "theorem OMA.disproof" in drop
    assert "sorry" not in drop
    assert "native_decide" not in drop


def test_readme_matches_renderer() -> None:
    subprocess.run(
        [sys.executable, "scripts/render_readme.py", "--check"],
        cwd=ROOT,
        check=True,
    )


def test_hygiene_passes() -> None:
    subprocess.run([sys.executable, "scripts/lean_hygiene.py"], cwd=ROOT, check=True)
