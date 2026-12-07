#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify README.md embeds results/lean_axioms_verbatim.txt byte-for-byte with zero Classical.choice."""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
AXIOMS = ROOT / "results" / "lean_axioms_verbatim.txt"


def main() -> int:
    expected = AXIOMS.read_text(encoding="utf-8").strip().replace("\r\n", "\n")
    readme_txt = README.read_text(encoding="utf-8").replace("\r\n", "\n")
    m = re.search(
        r"<!-- AXIOMS_VERBATIM_START -->\n(.*?)\n<!-- AXIOMS_VERBATIM_END -->",
        readme_txt,
        flags=re.DOTALL,
    )
    if not m:
        print("FAIL: AXIOMS_VERBATIM_START/END block missing in README.md", file=sys.stderr)
        return 1
    actual = m.group(1).strip()
    if actual != expected:
        print("FAIL: README.md axiom block differs from results/lean_axioms_verbatim.txt!", file=sys.stderr)
        return 1
    for bad in ("Classical.choice", "sorryAx", "ofReduceBool", "trustCompiler"):
        if bad in actual:
            print(f"FAIL: forbidden axiom `{bad}` present in axiom receipt!", file=sys.stderr)
            return 1
    decl_count = len(re.findall(r"^'", actual, flags=re.MULTILINE))
    assert decl_count == 38, f"Expected 38 audited declarations, found {decl_count}"
    print(f"PASS: README.md axiom block matches results/lean_axioms_verbatim.txt byte-for-byte ({decl_count}/38 declarations, zero Classical.choice, zero sorryAx).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
