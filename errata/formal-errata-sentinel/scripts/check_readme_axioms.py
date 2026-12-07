#!/usr/bin/env python3
"""Verify README.md contains the exact verbatim Lean 4.35.0 `#print axioms` output
from `lean/AXIOMS_VERBATIM.txt` and contains zero forbidden axioms."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> int:
    axioms = (ROOT / "lean" / "AXIOMS_VERBATIM.txt").read_text(encoding="utf-8").strip().replace("\r\n", "\n")
    readme = (ROOT / "README.md").read_text(encoding="utf-8").replace("\r\n", "\n")
    for bad in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if bad in axioms:
            print(f"FAIL: forbidden axiom {bad} found in lean/AXIOMS_VERBATIM.txt", file=sys.stderr)
            return 1
    if axioms not in readme:
        print("FAIL: README.md does not contain verbatim lean/AXIOMS_VERBATIM.txt!", file=sys.stderr)
        return 1
    n_lines = len([l for l in axioms.splitlines() if l.strip()])
    print(f"[PASS] README.md matches lean/AXIOMS_VERBATIM.txt verbatim ({n_lines} declarations, 0 Classical.choice).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
