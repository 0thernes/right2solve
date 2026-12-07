#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Anti-drift check: verifies that the verbatim `#print axioms` excerpt in README.md
matches the freshly generated `results/lean_axioms.txt` and contains zero forbidden axioms.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    ax_path = ROOT / "results" / "lean_axioms.txt"
    readme_path = ROOT / "README.md"
    assert ax_path.exists(), f"Missing {ax_path}"
    assert readme_path.exists(), f"Missing {readme_path}"

    ax_raw = ax_path.read_text(encoding="utf-8")
    readme_raw = readme_path.read_text(encoding="utf-8")

    # Normalize multi-line axiom prints
    ax_norm = re.sub(r"\n\s+", " ", ax_raw)
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in ax_norm, f"Forbidden axiom {forbidden} in lean_axioms.txt"

    # Extract flagship Palomar lines and confirm every one appears verbatim in README.md
    palomar_lines = [
        l.strip()
        for l in ax_norm.splitlines()
        if l.strip().startswith("'Palomar.")
    ]
    assert len(palomar_lines) == 7, f"Expected 7 Palomar flagship axiom lines, found {len(palomar_lines)}"

    readme_norm = re.sub(r"\n\s+", " ", readme_raw)
    missing = [l for l in palomar_lines if l not in readme_norm]
    assert not missing, f"README.md missing verbatim Palomar axiom lines:\n" + "\n".join(missing)
    print(f"check_readme_axioms: PASS ({len(palomar_lines)} flagship Palomar axiom lines verified verbatim in README.md)")


if __name__ == "__main__":
    main()
