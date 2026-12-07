"""Cryptographic integrity, ledger conservation, and Lean axiom-audit tests."""
from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def test_data_manifest_sha256_integrity() -> None:
    manifest = ROOT / "data" / "MANIFEST.sha256"
    lines = [l.strip() for l in manifest.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) >= 3
    for line in lines:
        digest, rel = line.split("  ", 1)
        target = ROOT / "data" / rel
        assert target.exists(), f"Missing manifest file: {rel}"
        assert sha256_file(target) == digest, f"SHA-256 mismatch on {rel}"


def test_errata_catalog_rule_r7_classification_and_completeness() -> None:
    allowed_r7 = {
        "bug", "error", "issue", "problem", "concern",
        "dilemma", "conflict", "gap", "hole", "blindspot",
    }
    cat = json.loads((ROOT / "data" / "errata_catalog.json").read_text(encoding="utf-8"))
    dossiers = cat["dossiers"]
    assert len(dossiers) == 12
    ids = [d["id"] for d in dossiers]
    assert ids == [f"ERR-{i:02d}" for i in range(1, 13)]
    for d in dossiers:
        assert d["r7_class"] in allowed_r7
        assert d["severity"] in {"critical", "high", "medium"}
        assert d["summary"] and d["upstream_files"]


def test_lts_snapshot_ledger_conservation() -> None:
    snap = json.loads((ROOT / "data" / "lts_snapshot_2026_12_06.json").read_text(encoding="utf-8"))
    sl = snap["solved_ledger"]
    assert sum(sl["count_by_outcome"].values()) == sl["total_records"] == 42_934
    assert sum(sl["points_by_outcome"].values()) == sl["total_points"] == 1_202_593
    assert snap["placeholder_audit"]["unguarded_count"] == 226
    assert snap["wikipedia_audit"]["by_outcome"]["pending"] == 6
    assert len(snap["wikipedia_audit"]["pending_entries"]) == 6


def test_lean_axioms_verbatim_zero_classical_choice() -> None:
    txt = (ROOT / "lean" / "AXIOMS_VERBATIM.txt").read_text(encoding="utf-8")
    for forbidden in ["Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]:
        assert forbidden not in txt
    lines = [l for l in txt.splitlines() if l.strip()]
    assert len(lines) == 48


def test_lean_negative_tamper_script_passes() -> None:
    r = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "test_lean_negative_tamper.py")],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"Negative tamper test failed:\n{r.stdout}\n{r.stderr}"
