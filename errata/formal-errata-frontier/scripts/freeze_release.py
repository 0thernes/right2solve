#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Freeze canonical PDF, deterministic clean-room arXiv tarball (with tectonic
compile verification), and SHA-256 manifests (`data/MANIFEST.sha256`,
`CHECKSUMS.sha256`, and `MANIFEST.sha256`).
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"

SKIP_DIRS = {
    ".git",
    ".lake",
    ".venv",
    "target",
    "build",
    "__pycache__",
    ".pytest_cache",
    "bin",
}


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_tectonic() -> str:
    env_t = os.environ.get("TECTONIC_BIN", "").strip()
    if env_t and Path(env_t).exists():
        return env_t
    found = shutil.which("tectonic")
    if found:
        return found
    local_bin = Path.home() / ".local" / "bin" / ("tectonic.exe" if os.name == "nt" else "tectonic")
    if local_bin.exists():
        return str(local_bin)
    raise FileNotFoundError("tectonic binary not found; set TECTONIC_BIN or install tectonic")


def freeze_pdf_and_arxiv() -> None:
    DIST.mkdir(parents=True, exist_ok=True)
    src_pdf = ROOT / "paper" / "build" / "main.pdf"
    dst_pdf = DIST / "Donahue_2026_lts_formal_errata_frontier.pdf"
    assert src_pdf.exists(), f"Missing compiled monograph PDF: {src_pdf}"
    shutil.copy2(src_pdf, dst_pdf)
    print(f"[1/4] Froze PDF: {dst_pdf.name} ({dst_pdf.stat().st_size:,} B, sha256={sha256_file(dst_pdf)})")

    tar_path = DIST / "arxiv_submission.tar.gz"
    members = [
        (ROOT / "paper" / "main.tex", "main.tex"),
        (ROOT / "paper" / "references.bib", "references.bib"),
        (ROOT / "paper" / "build" / "main.bbl", "main.bbl"),
        (ROOT / "paper" / "figures" / "fig1_errata_taxonomy.pdf", "figures/fig1_errata_taxonomy.pdf"),
        (ROOT / "paper" / "figures" / "fig2_manin_and_holyhedron.pdf", "figures/fig2_manin_and_holyhedron.pdf"),
        (ROOT / "paper" / "figures" / "fig3_six_kernel_polyglot.pdf", "figures/fig3_six_kernel_polyglot.pdf"),
        (ROOT / "paper" / "figures" / "fig4_quantum_sic_and_qrng.pdf", "figures/fig4_quantum_sic_and_qrng.pdf"),
    ]
    with tarfile.open(tar_path, "w:gz", format=tarfile.USTAR_FORMAT) as tf:
        for src, arcname in members:
            assert src.exists(), f"Missing arXiv member: {src}"
            ti = tf.gettarinfo(str(src), arcname=arcname)
            ti.uid = 0
            ti.gid = 0
            ti.uname = ""
            ti.gname = ""
            ti.mtime = 1767225600
            with src.open("rb") as f:
                tf.addfile(ti, f)
    print(f"[2/4] Packaged arXiv tarball: {tar_path.name} ({tar_path.stat().st_size:,} B, sha256={sha256_file(tar_path)})")

    tectonic = find_tectonic()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(td_path)
        out_dir = td_path / "out"
        out_dir.mkdir()
        r = subprocess.run(
            [tectonic, "-X", "compile", "main.tex", "--outdir", str(out_dir)],
            cwd=str(td_path),
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"Clean-room arXiv compile FAILED (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
        if "warning:" in r.stderr.lower():
            raise RuntimeError(f"Clean-room arXiv compile emitted warnings:\n{r.stderr}")
        cr_pdf = out_dir / "main.pdf"
        assert cr_pdf.exists() and cr_pdf.stat().st_size > 100_000
        print(f"[3/4] Clean-room arXiv compile PASS: {cr_pdf.stat().st_size:,} B, 0 warnings, 0 errors")


def write_checksums() -> None:
    # data/MANIFEST.sha256
    data_dir = ROOT / "data"
    dlines = []
    for p in sorted(data_dir.rglob("*")):
        if p.is_file() and p.name != "MANIFEST.sha256":
            dlines.append(f"{sha256_file(p)}  {p.relative_to(data_dir).as_posix()}")
    (data_dir / "MANIFEST.sha256").write_text("\n".join(dlines) + "\n", encoding="utf-8")

    # CHECKSUMS.sha256 (release artifacts, frozen receipts, vector figures, evidence corpus)
    rel_targets: list[Path] = []
    for sub in ("dist", "results", "paper/figures", "data"):
        sub_dir = ROOT / sub
        if sub_dir.exists():
            for p in sorted(sub_dir.rglob("*")):
                if p.is_file():
                    rel_targets.append(p)
    clines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in rel_targets]
    (ROOT / "CHECKSUMS.sha256").write_text("\n".join(clines) + "\n", encoding="utf-8")

    # MANIFEST.sha256 (all repo files excluding build caches, .git, and MANIFEST.sha256 itself)
    mlines = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if p.name == "MANIFEST.sha256" and rel.parent == Path("."):
            continue
        if p.suffix in {".exe", ".o", ".obj", ".pdb", ".bundle", ".pyc"}:
            continue
        mlines.append(f"{sha256_file(p)}  {rel.as_posix()}")
    (ROOT / "MANIFEST.sha256").write_text("\n".join(mlines) + "\n", encoding="utf-8")
    print(f"[4/4] Wrote data/MANIFEST.sha256 ({len(dlines)}), CHECKSUMS.sha256 ({len(clines)}), MANIFEST.sha256 ({len(mlines)})")


def main() -> int:
    freeze_pdf_and_arxiv()
    write_checksums()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
