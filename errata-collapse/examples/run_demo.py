#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Minimal runnable example exercising all 5 differential oracles and printing a summary."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import oracle_py  # noqa: E402


def _exe(stem: str) -> str:
    return f"{stem}.exe" if os.name == "nt" else stem


def main() -> int:
    reports = [oracle_py.compute_oracle_report()]
    bins = [
        (REPO_ROOT / "engines" / "rust" / "target" / "release" / _exe("lts-errata-oracle"), ["--verify-json"]),
        (REPO_ROOT / "engines" / "zig" / "zig-out" / "bin" / _exe("zig_oracle"), []),
        (REPO_ROOT / "engines" / "c_asm" / "build" / _exe("c_oracle"), []),
        (REPO_ROOT / "engines" / "cpp" / "build" / _exe("cpp_oracle"), []),
    ]
    for b, args in bins:
        if b.exists():
            out = subprocess.check_output([str(b), *args], text=True)
            reports.append(json.loads(out))
    for r in reports:
        print(f"[{r['engine']:16s}] E4(P1/P2)={r['e4_p1_b10']}/{r['e4_p2_b10']} "
              f"E5(buggy/fixed)={r['e5_buggy_sq']}/{r['e5_fixed_sq']} "
              f"E6(inv)={r['e6_phi_inv']} "
              f"TrackB(checks/mismatches)={r['track_b_exhaustive_checks']}/{r['track_b_mismatches']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
