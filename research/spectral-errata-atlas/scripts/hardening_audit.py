#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exhaustive 3-cycle syntax, link, embargo, hygiene, and index auditor for lts-spectral-errata-atlas."""
from __future__ import annotations

import ast
import json
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
SKIP_DIRS = {".lake", "target", ".git", "__pycache__", ".pytest_cache", ".zig-cache", "zig-out", "build"}
BIN_EXTS = {".exe", ".obj", ".o", ".dll", ".so", ".wasm", ".pdf", ".png", ".olean", ".ilean", ".bundle", ".gz", ".pyc", ".pyo", ".a", ".lib"}


def main() -> int:
    write_index = "--write-index" in sys.argv
    files: list[tuple[str, pathlib.Path]] = []
    stray_bins: list[str] = []
    for p in sorted(ROOT.rglob("*")):
        if p.is_dir():
            continue
        if any(part in SKIP_DIRS for part in p.parts):
            continue
        rel = p.relative_to(ROOT).as_posix()
        if p.suffix.lower() in (".exe", ".obj", ".o"):
            stray_bins.append(rel)
            continue
        files.append((rel, p))

    print(f"Indexed files: {len(files)} | Stray compiled binaries: {len(stray_bins)}")
    for b in stray_bins:
        print(f"  [stray bin] {b}")

    # Cycle 1: Syntax validation across .py, .json, .yml, .yaml
    syntax_errs: list[tuple[str, str, str]] = []
    for rel, p in files:
        if p.suffix == ".py":
            try:
                ast.parse(p.read_text(encoding="utf-8"), filename=rel)
            except Exception as exc:
                syntax_errs.append(("py_syntax", rel, str(exc)))
        elif p.suffix == ".json":
            try:
                json.loads(p.read_text(encoding="utf-8"))
            except Exception as exc:
                syntax_errs.append(("json_syntax", rel, str(exc)))
        elif p.suffix in (".yml", ".yaml"):
            try:
                yaml.safe_load(p.read_text(encoding="utf-8"))
            except Exception as exc:
                syntax_errs.append(("yaml_syntax", rel, str(exc)))

    # Cycle 2: Relative markdown link audit across every .md file
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    broken_links: list[tuple[str, str]] = []
    for rel, p in files:
        if p.suffix == ".md":
            txt = p.read_text(encoding="utf-8")
            for m in link_re.finditer(txt):
                href = m.group(1).strip()
                if href.startswith(("http://", "https://", "mailto:", "#", "file://")):
                    continue
                href_clean = href.split("#")[0]
                if not href_clean:
                    continue
                target = (p.parent / href_clean).resolve()
                if not target.exists():
                    broken_links.append((rel, href))

    # Cycle 3: Placeholders, embargo, legal attribution, Lean forbidden keywords
    policy_hits: list[tuple[str, str]] = []
    embargo_re = re.compile("['\u2018]\u00ab['\u2019]|'\u00ab'|#eval\\s+IO\\.println")
    ph_re = re.compile(r"TODO\(fill\)|\{\{(PROJECT_NAME|DESCRIPTION|OWNER|YEAR|DATE)\}\}")
    for rel, p in files:
        if p.suffix.lower() in BIN_EXTS:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if rel not in ("scripts/Audit-Repo.ps1", "scripts/audit-repo.sh", "scripts/hardening_audit.py") and ph_re.search(txt):
            policy_hits.append(("placeholder", rel))
        if rel not in ("tests/test_all.py", "scripts/hardening_audit.py") and embargo_re.search(txt):
            policy_hits.append(("embargo", rel))
        if rel not in ("tests/test_all.py", "AGENTS.md", "HARDENING_LOG.md", "scripts/hardening_audit.py") and ("0thernes " + "LLC") in txt:
            policy_hits.append(("llc_entity", rel))
        if rel.startswith("lean/") and p.suffix == ".lean" and rel != "lean/PalomarChallenge.lean":
            code = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
            code = re.sub(r"--[^\n]*", "", code)
            for kw in ("sorry", "admit", "native_decide", "implemented_by", "@[extern]", "unsafe", "partial"):
                if re.search(rf"\b{re.escape(kw)}\b", code):
                    policy_hits.append((f"lean_kw_{kw}", rel))

    print(f"Cycle 1 syntax errors:        {len(syntax_errs)}")
    for e in syntax_errs:
        print(" ", e)
    print(f"Cycle 2 broken relative links:{len(broken_links)}")
    for bl in broken_links:
        print(" ", bl)
    print(f"Cycle 3 policy/hygiene hits:  {len(policy_hits)}")
    for ph in policy_hits:
        print(" ", ph)

    if write_index:
        lines = [
            "<!-- SPDX-License-Identifier: CC-BY-4.0 -->",
            "<!-- Copyright (c) 2026 Alexander Stephen Donahue -->",
            "",
            "# Repository Index & Table of Contents (`INDEX.md`)",
            "",
            f"Complete file-by-file inventory of `lts-spectral-errata-atlas` (`v1.0.0`, `{len(files)}` indexed artifacts, excluding transient build caches).",
            "",
            "| # | Path | Bytes | Lines | Category |",
            "| ---: | :--- | ---: | ---: | :--- |",
        ]
        for idx, (rel, p) in enumerate(files, 1):
            sz = p.stat().st_size
            if p.suffix.lower() in BIN_EXTS:
                lc = "binary"
            else:
                lc = str(len(p.read_text(encoding="utf-8", errors="ignore").splitlines()))
            top = rel.split("/")[0] if "/" in rel else "root"
            lines.append(f"| {idx} | `{rel}` | {sz:,} | {lc} | `{top}` |")
        with open(ROOT / "INDEX.md", "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(lines) + "\n")
        print(f"Wrote INDEX.md with {len(files)} entries.")

    if syntax_errs or broken_links or policy_hits:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
