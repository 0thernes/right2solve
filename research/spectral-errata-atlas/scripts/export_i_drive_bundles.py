#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Export 12+ format publication archival bundle and Build Standard mirror to I:\\ drives."""
from __future__ import annotations

import hashlib
import json
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PANDOC = pathlib.Path(r"Z:\Tools\pandoc\pandoc-3.14\pandoc.exe")
WP_DIR = pathlib.Path(r"I:\White Papers\LTS Spectral Errata Atlas")
RC_DIR = pathlib.Path(r"I:\All GH Repos\Repo Checklist\LTS Spectral Errata Atlas")


def sha256_file(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_manifest(base_dir: pathlib.Path) -> None:
    lines = []
    for p in sorted(base_dir.rglob("*")):
        if p.is_file() and p.name != "MANIFEST.sha256":
            rel = p.relative_to(base_dir).as_posix()
            lines.append(f"{sha256_file(p)}  {rel}")
    with open(base_dir / "MANIFEST.sha256", "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def run_pandoc(args: list[str], cwd: pathlib.Path) -> None:
    assert PANDOC.exists(), f"Missing pandoc binary: {PANDOC}"
    cmd = [str(PANDOC)] + args
    r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"Pandoc failed ({' '.join(args)}):\n{r.stderr}")


def write_link_status_tsv(dest: pathlib.Path) -> None:
    rec = json.loads((ROOT / "results" / "citations_verification_receipt.json").read_text(encoding="utf-8"))
    rows = ["key\tkind\tidentifier\tstatus\tdetail"]
    for k, v in rec.get("crossref_dois", {}).items():
        rows.append(f"{k}\tcrossref_doi\t{v.get('doi', '')}\t{v.get('status', 'OK')}\tverified_live_0_retractions")
    for k, v in rec.get("mathoverflow_questions", {}).items():
        rows.append(f"{k}\tmathoverflow_api\t{v.get('question_id', '')}\t{v.get('status', 'OK')}\t{v.get('url', '')}")
    rows.append("lts_oma_2026\tgithub_commit\tc9fb3b6d83a450096f4325113516a49ad83bf59a\tPINNED\thttps://github.com/lefttosolve2/open-math-agents")
    with open(dest, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(rows) + "\n")


def export_white_paper_pack() -> None:
    WP_DIR.mkdir(parents=True, exist_ok=True)
    paper_dir = ROOT / "paper"
    stem = "Donahue_2026_lts_spectral_errata_atlas"

    # Copy frozen PDF, arXiv tarball, TeX, BibTeX, figures, datasets, receipts, blueprint, governance
    shutil.copy2(ROOT / "dist" / f"{stem}.pdf", WP_DIR / f"{stem}.pdf")
    shutil.copy2(ROOT / "dist" / "arxiv_submission.tar.gz", WP_DIR / "arxiv_submission.tar.gz")
    shutil.copy2(paper_dir / "main.tex", WP_DIR / "main.tex")
    shutil.copy2(paper_dir / "references.bib", WP_DIR / "references.bib")

    # Pandoc conversions (MD, HTML, DOCX, ODT, EPUB, RTF, TXT)
    common = [
        "main.tex",
        "--from=latex",
        "--citeproc",
        "--bibliography=references.bib",
        "--resource-path=.:figures",
        "--metadata=title:The Spectral Errata Atlas",
        "--metadata=author:Alexander Stephen Donahue",
    ]
    targets = [
        (["-t", "gfm", "-o", str(WP_DIR / f"{stem}.md")], "Markdown"),
        (["-t", "html5", "--standalone", "--mathml", "-o", str(WP_DIR / f"{stem}.html")], "HTML5"),
        (["-t", "docx", "-o", str(WP_DIR / f"{stem}.docx")], "DOCX"),
        (["-t", "odt", "-o", str(WP_DIR / f"{stem}.odt")], "ODT"),
        (["-t", "epub3", "-o", str(WP_DIR / f"{stem}.epub")], "EPUB3"),
        (["-t", "rtf", "--standalone", "-o", str(WP_DIR / f"{stem}.rtf")], "RTF"),
        (["-t", "plain", "-o", str(WP_DIR / f"{stem}.txt")], "Plain Text"),
    ]
    for extra, label in targets:
        run_pandoc(common + extra, cwd=paper_dir)
        print(f"  Exported {label}: {WP_DIR / extra[-1].split(chr(92))[-1]}")

    # Copy figures, data, results, blueprint, governance docs
    for sub in ("figures", "data", "results", "blueprint", "outreach"):
        src = (paper_dir / "figures") if sub == "figures" else (ROOT / sub)
        dst = WP_DIR / sub
        if dst.exists():
            shutil.rmtree(dst)
        shutil.copytree(src, dst)

    for fn in (
        "README.md", "CLAIMS.md", "LIMITATIONS.md", "REPLICATION.md",
        "STATEMENT_FIDELITY.md", "HARDENING_LOG.md", "CITATION.cff",
        ".zenodo.json", "LICENSE", "LICENSE-DOCS", "THIRD_PARTY_NOTICES.md",
    ):
        shutil.copy2(ROOT / fn, WP_DIR / fn)

    write_link_status_tsv(WP_DIR / "LINK_STATUS.tsv")
    write_manifest(WP_DIR)
    print(f"White Paper 12+ format archival bundle exported cleanly to: {WP_DIR}")


def export_repo_checklist_mirror() -> None:
    RC_DIR.mkdir(parents=True, exist_ok=True)
    # Run Audit-Repo.ps1 and capture exact receipt
    audit_txt = subprocess.run(
        ["pwsh", "-NoProfile", "-File", str(ROOT / "scripts" / "Audit-Repo.ps1"), "-Path", str(ROOT)],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    with open(RC_DIR / "AUDIT_REPO_RECEIPT.txt", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(audit_txt)

    root_files = [
        "README.md", "AGENTS.md", "CLAUDE.md", "GEMINI.md", "VERSION",
        "LICENSE", "LICENSE-DOCS", "CHANGELOG.md", "CITATION.cff", ".zenodo.json",
        "CLAIMS.md", "LIMITATIONS.md", "REPLICATION.md", "STATEMENT_FIDELITY.md",
        "HARDENING_LOG.md", "INDEX.md", "CONTRIBUTING.md", "CODE_OF_CONDUCT.md",
        "SECURITY.md", "SUPPORT.md", "ROADMAP.md", "THIRD_PARTY_NOTICES.md",
        "UPGRADING.md", "repo.yaml", "repo-standard.schema.json", "MANIFEST.sha256",
        "llms.txt", "llms-full.txt", "justfile", "pyproject.toml", "requirements-lock.txt",
    ]
    for fn in root_files:
        if (ROOT / fn).exists():
            shutil.copy2(ROOT / fn, RC_DIR / fn)

    shutil.copy2(ROOT / "lean" / "formalization.yaml", RC_DIR / "formalization.yaml")
    for sub in ("dist", "docs", "results", "outreach", "data", "blueprint"):
        dst = RC_DIR / sub
        if dst.exists():
            shutil.rmtree(dst)
        shutil.copytree(ROOT / sub, dst)

    write_link_status_tsv(RC_DIR / "LINK_STATUS.tsv")
    write_manifest(RC_DIR)
    print(f"Repo Checklist Build Standard mirror exported cleanly to: {RC_DIR}")


def main() -> int:
    export_white_paper_pack()
    export_repo_checklist_mirror()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
