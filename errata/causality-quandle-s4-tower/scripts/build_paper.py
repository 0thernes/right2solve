#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Compile `paper/main.tex` via Tectonic, audit 0 undefined refs / 0.00 pt overfull hboxes,
freeze `dist/Donahue_2026_lts_causality_errata_frontier.pdf`, package & clean-room verify
`dist/arxiv_submission.tar.gz`, and render PNG previews of every page for visual inspection.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
BUILD_DIR = PAPER_DIR / "build"
DIST_DIR = ROOT / "dist"
RESULTS_DIR = ROOT / "results"
DIST_DIR.mkdir(parents=True, exist_ok=True)
BUILD_DIR.mkdir(parents=True, exist_ok=True)
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

TECTONIC_CANDIDATES = [
    r"C:\Users\Alexa\.local\bin\tectonic.exe",
    r"Z:\Tools\tectonic\tectonic.exe",
]


def find_tectonic() -> str:
    for c in TECTONIC_CANDIDATES:
        if os.path.isfile(c):
            return c
    return shutil.which("tectonic") or "tectonic"


def audit_log(log_path: Path) -> dict:
    txt = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else ""
    overfull = re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", txt)
    underfull = re.findall(r"Underfull \\hbox \(badness (\d+)\)", txt)
    undef_refs = re.findall(r"(?:Reference|Citation) `([^']+)' .* undefined", txt)
    max_overfull = max((float(x) for x in overfull), default=0.0)
    return {
        "overfull_count": len(overfull),
        "max_overfull_pt": round(max_overfull, 2),
        "underfull_count": len(underfull),
        "undefined_refs": undef_refs,
        "clean": len(undef_refs) == 0 and max_overfull == 0.0 and len(underfull) == 0,
    }


def main() -> int:
    tectonic = find_tectonic()
    p = subprocess.run(
        [tectonic, "-X", "compile", "main.tex", "--outdir", "build", "--keep-intermediates", "--keep-logs"],
        cwd=str(PAPER_DIR), capture_output=True, text=True, timeout=180,
    )
    if p.returncode != 0:
        print("Tectonic FAILED:")
        print(p.stdout)
        print(p.stderr)
        return 1

    pdf_built = BUILD_DIR / "main.pdf"
    log_built = BUILD_DIR / "main.log"
    bbl_built = BUILD_DIR / "main.bbl"
    audit = audit_log(log_built)

    frozen_pdf = DIST_DIR / "Donahue_2026_lts_causality_errata_frontier.pdf"
    shutil.copy2(pdf_built, frozen_pdf)

    # Render pages to scratch PNGs via pymupdf for visual audit
    import pymupdf
    doc = pymupdf.open(str(frozen_pdf))
    page_count = len(doc)
    preview_dir = Path(r"C:\Users\Alexa\.gemini\antigravity\brain\0bdde386-13d3-4350-aeaf-0858c24a939f\scratch\pdf_pages")
    preview_dir.mkdir(parents=True, exist_ok=True)
    for old in preview_dir.glob("*.png"):
        old.unlink()
    page_pngs = []
    for i, page in enumerate(doc, 1):
        pix = page.get_pixmap(dpi=160)
        out_png = preview_dir / f"page_{i:02d}.png"
        pix.save(str(out_png))
        page_pngs.append(str(out_png))
    doc.close()

    # Build clean-room arXiv tarball (main.tex + main.bbl + references.bib + figures/*.pdf)
    tar_path = DIST_DIR / "arxiv_submission.tar.gz"
    with tarfile.open(tar_path, "w:gz") as tf:
        tf.add(PAPER_DIR / "main.tex", arcname="main.tex")
        if bbl_built.exists():
            tf.add(bbl_built, arcname="main.bbl")
        tf.add(PAPER_DIR / "references.bib", arcname="references.bib")
        for fig in sorted((PAPER_DIR / "figures").glob("*.pdf")):
            tf.add(fig, arcname=f"figures/{fig.name}")

    # Clean-room test compile of unpacked tarball in a fresh temp directory
    with tempfile.TemporaryDirectory(prefix="lts_arxiv_clean_") as tmpdir:
        tmp = Path(tmpdir)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(tmp, filter="data")
        p_clean = subprocess.run(
            [tectonic, "-X", "compile", "main.tex"],
            cwd=str(tmp), capture_output=True, text=True, timeout=180,
        )
        clean_ok = p_clean.returncode == 0 and (tmp / "main.pdf").exists()

    report = {
        "tectonic_bin": tectonic,
        "pdf_path": str(frozen_pdf.relative_to(ROOT)),
        "pdf_bytes": frozen_pdf.stat().st_size,
        "page_count": page_count,
        "log_audit": audit,
        "arxiv_tarball": str(tar_path.relative_to(ROOT)),
        "arxiv_tarball_bytes": tar_path.stat().st_size,
        "arxiv_clean_room_compile": clean_ok,
        "preview_pngs": page_pngs,
    }
    (RESULTS_DIR / "paper_build_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0 if (audit["clean"] and clean_ok) else 2


if __name__ == "__main__":
    raise SystemExit(main())
