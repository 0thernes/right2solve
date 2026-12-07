#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify README.md verbatim #print axioms block matches results/lean_axioms.txt with zero banned axioms."""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BANNED = ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")


def main() -> None:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    axioms_txt = (ROOT / "results" / "lean_axioms.txt").read_text(encoding="utf-8").strip()

    m = re.search(r"<!-- AXIOMS_START -->\s*```text\s*(.*?)\s*```\s*<!-- AXIOMS_END -->", readme, re.S)
    if not m:
        print("[FAIL] Missing AXIOMS_START/AXIOMS_END block in README.md", file=sys.stderr)
        sys.exit(1)

    block = m.group(1).strip()
    if block != axioms_txt:
        print("[FAIL] README.md axiom block does not match results/lean_axioms.txt verbatim!", file=sys.stderr)
        sys.exit(1)

    for b in BANNED:
        if b in block:
            print(f"[FAIL] Banned axiom '{b}' found in audited axiom output!", file=sys.stderr)
            sys.exit(1)

    lines = [ln for ln in block.splitlines() if ln.strip()]
    if len(lines) != 68:
        print(f"[FAIL] Expected 68 audited headline declarations, got {len(lines)}", file=sys.stderr)
        sys.exit(1)

    print(f"[OK] README.md verbatim axiom block matches results/lean_axioms.txt ({len(lines)} declarations, ZERO Classical.choice, ZERO banned axioms).")


if __name__ == "__main__":
    main()
