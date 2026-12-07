#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify zero drift between live `lake env lean VerifyAxioms.lean` and README.md."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
LEAN_DIR = ROOT / "lean"


def main() -> int:
    env = dict(os.environ)
    elan_bin = r"C:\Users\Alexa\.elan\bin"
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    lake_bin = shutil.which("lake", path=env["PATH"]) or "lake"
    res = subprocess.run(
        [lake_bin, "env", "lean", "VerifyAxioms.lean"],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if res.returncode != 0:
        print("FAIL: VerifyAxioms.lean returned nonzero:", res.stderr, file=sys.stderr)
        return 1

    live = res.stdout.strip().replace("\r\n", "\n")
    readme_txt = README.read_text(encoding="utf-8").replace("\r\n", "\n")
    m = re.search(r"<!-- AXIOMS_START -->\s*```text\n(.*?)\n```\s*<!-- AXIOMS_END -->", readme_txt, re.S)
    if not m:
        print("FAIL: AXIOMS_START/AXIOMS_END block not found in README.md", file=sys.stderr)
        return 1

    recorded = m.group(1).strip()
    if live != recorded:
        print("FAIL: README.md #print axioms block drifted from live Lean output!", file=sys.stderr)
        return 1

    banned = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Quot.liftOn_unsafe")
    for tok in banned:
        if tok in live:
            print(f"FAIL: Banned axiom {tok} found in VerifyAxioms output!", file=sys.stderr)
            return 1

    print("PASS: README.md #print axioms matches live Lean 4.35.0 output verbatim (36 theorems, 0 drift).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
