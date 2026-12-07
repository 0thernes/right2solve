#!/usr/bin/env python3
"""Generate or verify `data/MANIFEST.sha256` across all frozen forensic snapshots, oracle outputs,
verifier PoC artifacts, Lean AXIOMS.txt, unified patch, frozen PDF, and arXiv tarball."""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "data" / "MANIFEST.sha256"

TRACKED_FILES = [
    "data/forensic_evidence_2026_12_06.json",
    "data/live_census_2026_12_07.json",
    "data/oracle_differential_results.json",
    "data/rust_oracle_w4_5000.json",
    "data/verifier_poc_results.json",
    "lean/AXIOMS.txt",
    "lean/comparator.json",
    "lean/formalization.yaml",
    "patches/lts_verifier_hardening.patch",
    "dist/Donahue_2026_lts_forensic_errata_frontier.pdf",
    "dist/arxiv_submission.tar.gz",
]


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_paths() -> list[str]:
    rels = list(TRACKED_FILES)
    snap_dir = ROOT / "data" / "lts_snapshot"
    if snap_dir.is_dir():
        for p in sorted(snap_dir.iterdir()):
            if p.is_file():
                rels.append(f"data/lts_snapshot/{p.name}")
    return sorted(set(rels))


def main() -> int:
    verify_mode = "--verify" in sys.argv
    if verify_mode:
        if not MANIFEST.is_file():
            print(f"FAIL: Missing {MANIFEST}", file=sys.stderr)
            return 1
        checked = 0
        for line in MANIFEST.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            expected, rel = line.split("  ", 1)
            fp = ROOT / rel
            if not fp.is_file():
                print(f"FAIL: Missing manifest file {rel}", file=sys.stderr)
                return 1
            actual = sha256_file(fp)
            if actual != expected:
                print(f"FAIL: SHA-256 mismatch for {rel}: expected {expected}, got {actual}", file=sys.stderr)
                return 1
            checked += 1
        print(f"[PASS] Verified SHA-256 checksums for all {checked} files in data/MANIFEST.sha256")
        return 0

    lines = []
    for rel in collect_paths():
        fp = ROOT / rel
        if not fp.is_file():
            print(f"WARN: Skipping missing {rel}", file=sys.stderr)
            continue
        lines.append(f"{sha256_file(fp)}  {rel}")
    MANIFEST.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    print(f"[PASS] Wrote {len(lines)} SHA-256 entries to {MANIFEST}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
