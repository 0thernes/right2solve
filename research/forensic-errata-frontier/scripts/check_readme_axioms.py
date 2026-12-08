#!/usr/bin/env python3
"""Verify that README.md's verbatim `#print axioms` block matches `lean/AXIOMS.txt` byte-for-byte
and contains strictly permitted standard Lean axioms (zero sorryAx, zero native_decide, zero custom axioms)."""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AXIOMS_FILE = ROOT / "lean" / "AXIOMS.txt"
README_FILE = ROOT / "README.md"

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    if not AXIOMS_FILE.is_file():
        print(f"FAIL: Missing {AXIOMS_FILE}", file=sys.stderr)
        return 1
    axioms_txt = AXIOMS_FILE.read_text(encoding="utf-8").strip()
    readme_txt = README_FILE.read_text(encoding="utf-8")

    m = re.search(
        r"<!-- BEGIN_VERBATIM_AXIOMS -->\s*```text\s*(.*?)\s*```\s*<!-- END_VERBATIM_AXIOMS -->",
        readme_txt,
        re.DOTALL,
    )
    if not m:
        print("FAIL: README.md missing BEGIN_VERBATIM_AXIOMS / END_VERBATIM_AXIOMS block", file=sys.stderr)
        return 1

    readme_block = m.group(1).strip()
    if readme_block != axioms_txt:
        print("FAIL: README.md verbatim axioms block drifted from lean/AXIOMS.txt!", file=sys.stderr)
        return 1

    lines = [l.strip() for l in axioms_txt.splitlines() if l.strip()]
    if len(lines) != 12:
        print(f"FAIL: Expected 12 Palomar theorem axiom lines, got {len(lines)}", file=sys.stderr)
        return 1

    for line in lines:
        if any(bad in line for bad in ("sorryAx", "ofReduceBool", "trustCompiler")):
            print(f"FAIL: Forbidden axiom in line: {line}", file=sys.stderr)
            return 1
        if "does not depend on any axioms" in line:
            continue
        am = re.search(r"depends on axioms: \[(.*?)\]", line)
        if not am:
            print(f"FAIL: Could not parse axiom line: {line}", file=sys.stderr)
            return 1
        used = {x.strip() for x in am.group(1).split(",") if x.strip()}
        extra = used - PERMITTED
        if extra:
            print(f"FAIL: Unpermitted axioms {extra} in line: {line}", file=sys.stderr)
            return 1

    print(f"[PASS] README.md verbatim #print axioms matches lean/AXIOMS.txt ({len(lines)} Palomar theorems, strictly within {sorted(PERMITTED)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
