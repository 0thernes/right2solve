#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Fail if a proof module contains sorry, admit, native_decide, or a custom axiom.

Challenge stubs and upstream snapshots are excluded and counted. A hit is a
declaration or tactic, not the word appearing inside a comment or docstring.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

STUB_NAMES = {"Challenge.lean", "PalomarChallenge.lean"}
SKIP_DIR_PARTS = {
    ".git",
    ".lake",
    "node_modules",
    "data",
    "lts_snapshot",
    "fixtures",
    "lts_evidence",
    "lts_2026_12_07_snapshot",
    "lts_2026_12_07_wave2_snapshot",
}

TOKEN = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM_DECL = re.compile(r"(?m)^[ \t]*axiom\b")


def strip_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("-/", i):
                    depth -= 1
                    i += 2
                elif src.startswith("/-", i):
                    depth += 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == "'":
            # Lean character literal, including '"', '\n', and '\''.
            out.append(src[i])
            i += 1
            if i < n and src[i] == "\\":
                out.append(src[i])
                i += 1
            if i < n:
                out.append(src[i])
                i += 1
            if i < n and src[i] == "'":
                out.append(src[i])
                i += 1
            continue
        if src[i] == '"':
            out.append(src[i])
            i += 1
            while i < n:
                out.append(src[i])
                if src[i] == "\\" and i + 1 < n:
                    out.append(src[i + 1])
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def classify(path: Path) -> str:
    if any(part in SKIP_DIR_PARTS for part in path.parts):
        return "snapshot"
    if path.name in STUB_NAMES:
        return "stub"
    if "lts-compat" in path.parts:
        return "compat"
    return "proof"


def scan(root: Path) -> tuple[list[str], dict[str, int]]:
    errors: list[str] = []
    counts = {"proof": 0, "stub": 0, "snapshot": 0, "compat": 0}
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts or ".git" in path.parts:
            continue
        kind = classify(path)
        counts[kind] += 1
        if kind == "snapshot":
            continue
        text = strip_comments(path.read_text(encoding="utf-8", errors="replace"))
        rel = path.relative_to(root).as_posix()
        for lineno, line in enumerate(text.splitlines(), 1):
            for match in TOKEN.finditer(line):
                token = match.group(1)
                if kind == "stub" and token in {"sorry", "admit"}:
                    continue
                errors.append(f"{rel}:{lineno}: {token}")
            if AXIOM_DECL.search(line):
                errors.append(f"{rel}:{lineno}: custom axiom declaration")
    return errors, counts


def main() -> int:
    errors, counts = scan(ROOT)
    print(
        "lean hygiene: "
        f"{counts['proof']} proof files, {counts['stub']} challenge stubs, "
        f"{counts['snapshot']} upstream snapshots, {counts['compat']} compat files"
    )
    if errors:
        print(f"FAIL: {len(errors)} hygiene hit(s)", file=sys.stderr)
        for err in errors[:80]:
            print(f"  {err}", file=sys.stderr)
        return 1
    print("PASS: proof and compat modules have no sorry, admit, native_decide, or custom axiom.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
