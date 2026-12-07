#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Verify zero drift between results/AXIOMS.txt (fresh verbatim Lean `#print axioms` output)
and the verbatim axiom block embedded in README.md.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    axioms_txt = (REPO_ROOT / "results" / "AXIOMS.txt").read_text(encoding="utf-8").strip()
    readme_txt = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    if axioms_txt not in readme_txt:
        print("DRIFT DETECTED: verbatim results/AXIOMS.txt block not found in README.md", file=sys.stderr)
        return 1
    print("OK: README.md contains verbatim results/AXIOMS.txt with zero drift.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
