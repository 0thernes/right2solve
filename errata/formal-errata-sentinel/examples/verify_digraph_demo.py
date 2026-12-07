#!/usr/bin/env python3
"""Runnable example demonstrating exact Cauchy-Sturm classification of C_4, C_5,
and non-monotone chord-girth stabilization on C_5 + single chord."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_oracle  # noqa: E402


def main() -> None:
    c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    cases = [
        ("C_4 (4-cycle, mo-107437 boundary)", 4, c4),
        ("C_5 (5-cycle, girth 5, first open-LHP)", 5, c5),
        ("C_5 + (0->4) [girth-2 chord, {2,5}]", 5, c5 + [(0, 4)]),
        ("C_5 + (0->3) [girth-3 chord, {3,5}]", 5, c5 + [(0, 3)]),
        ("C_5 + (0->2) [girth-4 chord, {4,5}]", 5, c5 + [(0, 2)]),
    ]
    for name, n, edges in cases:
        cp = verify_oracle.charpoly_faddeev_exact(verify_oracle.build_block_m(n, edges))
        triad = verify_oracle.classify_charpoly_exact(cp)
        print(f"{name:44s} -> triad={triad}")


if __name__ == "__main__":
    main()
