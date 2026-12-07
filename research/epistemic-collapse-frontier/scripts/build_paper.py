#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Compile `paper/main.tex` via Tectonic, audit for 0 undefined refs/citations and
0.00 pt overfull hboxes, copy to `dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`,
and build + clean-room verify `dist/arxiv_submission.tar.gz`.
"""
from __future__ import annotations

import json
import pathlib
import re
import shutil
import subprocess
import tarfile
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
DIST_DIR = ROOT / "dist"
DIST_DIR.mkdir(parents=True, exist_ok=True)
TECTONIC = pathlib.Path(r"C:\Users\Alexa\.local\bin\tectonic.exe")


def run_tectonic(tex_path: pathlib.Path, out_dir: pathlib.Path) -> tuple[int, str, str]:
    exe = str(TECTONIC) if TECTONIC.exists() else (shutil.which("tectonic") or "tectonic")
    proc = subprocess.run(
        [exe, "-X", "compile", str(tex_path), "--outdir", str(out_dir), "--keep-logs"],
        check=False,
        cwd=str(tex_path.parent),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return proc.returncode, proc.stdout, proc.stderr


def main() -> int:
    rc, out, err = run_tectonic(PAPER_DIR / "main.tex", PAPER_DIR)
    combined = out + "\n" + err
    log_path = PAPER_DIR / "main.log"
    log_txt = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else ""

    if rc != 0:
        print(combined)
        print(log_txt[-4000:])
        return rc

    overfull = re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log_txt)
    undef_refs = re.findall(r"Reference `[^']+' on page \d+ undefined|Citation `[^']+' on page \d+ undefined|There were undefined", log_txt)
    pdf_src = PAPER_DIR / "main.pdf"
    pdf_dst = DIST_DIR / "Donahue_2026_lts_epistemic_collapse_frontier.pdf"
    shutil.copy2(pdf_src, pdf_dst)

    # Build clean-room arXiv tarball (main.tex, refs.bib, main.bbl if present, figures/*.pdf)
    tar_path = DIST_DIR / "arxiv_submission.tar.gz"
    with tarfile.open(tar_path, "w:gz") as tf:
        tf.add(PAPER_DIR / "main.tex", arcname="main.tex")
        tf.add(PAPER_DIR / "refs.bib", arcname="refs.bib")
        for fig in sorted((PAPER_DIR / "figures").glob("*.pdf")):
            tf.add(fig, arcname=f"figures/{fig.name}")

    # Clean-room verification: extract tarball into a fresh temp dir and compile with Tectonic!
    clean_ok = False
    with tempfile.TemporaryDirectory() as td:
        td_path = pathlib.Path(td)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(td_path, filter="data")
        rc2, _, _ = run_tectonic(td_path / "main.tex", td_path)
        clean_ok = rc2 == 0 and (td_path / "main.pdf").exists()

    report = {
        "pdf_path": str(pdf_dst.relative_to(ROOT).as_posix()),
        "pdf_bytes": pdf_dst.stat().st_size,
        "arxiv_tarball": str(tar_path.relative_to(ROOT).as_posix()),
        "arxiv_tarball_bytes": tar_path.stat().st_size,
        "arxiv_clean_room_compile_ok": clean_ok,
        "overfull_hbox_count": len(overfull),
        "max_overfull_pt": max((float(x) for x in overfull), default=0.0),
        "undefined_refs_or_citations": undef_refs,
        "ok": rc == 0 and clean_ok and len(overfull) == 0 and len(undef_refs) == 0,
    }
    (ROOT / "results" / "paper_build_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
