#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Export self-contained archival white-paper and repository-audit packs to
external backup/archival roots (Build Standard A35).

Usage:
  python scripts/export_i_drive_packs.py --white-papers-dir "<path>" --repo-checklist-dir "<path>"
"""
from __future__ import annotations

import argparse
import hashlib
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def copy_entry(src: Path, dst: Path) -> None:
    if src.is_dir():
        if dst.exists():
            shutil.rmtree(dst)
        shutil.copytree(
            src,
            dst,
            ignore=shutil.ignore_patterns("build", "__pycache__", "*.exe", "*.pdb", "*.o", "*.obj"),
        )
    elif src.is_file():
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    else:
        raise FileNotFoundError(f"Missing export source: {src}")


def write_pack_checksums(pack_dir: Path) -> int:
    lines = []
    for p in sorted(pack_dir.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS.txt":
            lines.append(f"{sha256_file(p)}  {p.relative_to(pack_dir).as_posix()}")
    (pack_dir / "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(lines)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--white-papers-dir", required=True, help="Target white-paper pack directory")
    parser.add_argument("--repo-checklist-dir", required=True, help="Target repo-checklist pack directory")
    args = parser.parse_args()

    wp_dir = Path(args.white_papers_dir)
    rc_dir = Path(args.repo_checklist_dir)
    wp_dir.mkdir(parents=True, exist_ok=True)
    rc_dir.mkdir(parents=True, exist_ok=True)

    # 1. White-Paper Pack (manuscript, arXiv tarball, sources, figures, receipts, ledgers)
    wp_items = [
        "dist/Donahue_2026_lts_formal_errata_frontier.pdf",
        "dist/arxiv_submission.tar.gz",
        "paper/main.tex",
        "paper/references.bib",
        "paper/figures",
        "results",
        "data/lts_evidence/errata_corpus.json",
        "data/MANIFEST.sha256",
        "lean/STATEMENT_FIDELITY.md",
        "lean/comparator.json",
        "formalization.yaml",
        "CLAIMS.md",
        "LIMITATIONS.md",
        "ERRATA.md",
        "DEVIATIONS.md",
        "FALSIFIABILITY.md",
        "REPLICATION.md",
        "CITATION.cff",
        ".zenodo.json",
        "HARDENING_LOG.md",
        "docs/preregistration.md",
        "docs/LITERATURE_SEARCH_LOG.md",
        "docs/reviews",
        "LICENSE",
        "LICENSE-DOCS",
    ]
    for rel in wp_items:
        copy_entry(ROOT / rel, wp_dir / rel)
    # Also place top-level copies of PDF & arXiv tarball for one-click access
    shutil.copy2(ROOT / "dist/Donahue_2026_lts_formal_errata_frontier.pdf", wp_dir / "Donahue_2026_lts_formal_errata_frontier.pdf")
    shutil.copy2(ROOT / "dist/arxiv_submission.tar.gz", wp_dir / "arxiv_submission.tar.gz")
    wp_count = write_pack_checksums(wp_dir)
    print(f"[PACK 1] Exported White-Paper Pack ({wp_count} files) -> {wp_dir}")

    # 2. Repo-Checklist Pack (Build Standard compliance, full git bundle, outreach, hardening logs, checksums)
    rc_items = [
        "README.md",
        "repo.yaml",
        "repo-standard.schema.json",
        "formalization.yaml",
        "VERSION",
        "CHANGELOG.md",
        "CLAIMS.md",
        "LIMITATIONS.md",
        "ERRATA.md",
        "REPLICATION.md",
        "HARDENING_LOG.md",
        "INDEX.md",
        "LINK_STATUS.tsv",
        "CHECKSUMS.sha256",
        "MANIFEST.sha256",
        "CITATION.cff",
        ".zenodo.json",
        "AGENTS.md",
        "THIRD_PARTY_NOTICES.md",
        "dist",
        "results",
        "outreach",
        "docs/reviews",
        "docs/media/social-preview.png",
        "LICENSE",
        "LICENSE-DOCS",
    ]
    for rel in rc_items:
        copy_entry(ROOT / rel, rc_dir / rel)

    # Create full offline git mirror bundle (Build Standard A35)
    bundle_path = rc_dir / "lts-formal-errata-frontier.bundle"
    r_bun = subprocess.run(
        ["git", "bundle", "create", str(bundle_path), "--all"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    if r_bun.returncode != 0:
        raise RuntimeError(f"git bundle failed: {r_bun.stderr}")

    # Capture fresh Audit-Repo.ps1 receipt inside Repo-Checklist Pack
    r_aud = subprocess.run(
        ["pwsh", "-NoProfile", "-File", str(ROOT / "scripts/Audit-Repo.ps1")],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    (rc_dir / "AUDIT_REPO_RECEIPT.txt").write_text(r_aud.stdout, encoding="utf-8")

    rc_count = write_pack_checksums(rc_dir)
    print(f"[PACK 2] Exported Repo-Checklist Pack ({rc_count} files + git bundle) -> {rc_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
