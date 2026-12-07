#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master end-to-end verification runner (`just all` / `python scripts/verify_all.py`)."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_step(label: str, cmd: list[str]) -> None:
    print(f"=== [{label}] ===")
    res = subprocess.run(cmd, cwd=str(ROOT))
    if res.returncode != 0:
        print(f"[FAIL] {label} exited with code {res.returncode}", file=sys.stderr)
        sys.exit(res.returncode)
    print(f"[PASS] {label}")


def main() -> None:
    py = sys.executable
    run_step("1. Six-Kernel Lean 4.35.0 Verification", [py, "scripts/verify_six_kernels.py"])
    run_step("2. Six Polyglot Native Verification Engines", [py, "scripts/run_all_oracles.py"])
    run_step("3. Python Differential, Property & Forensic Pytest", [py, "-m", "pytest", "-v", "tests/"])
    run_step("4. Live Crossref/DataCite/arXiv/OEIS Citations", [py, "scripts/verify_citations.py"])
    run_step("5. README Verbatim Axiom Guard", [py, "scripts/check_readme_axioms.py"])
    run_step("6. Quick Standalone Example", [py, "examples/verify_quick.py"])
    run_step("7. Cryptographic Timestamp Verification + Negative Test", [py, "scripts/stamp_timestamps.py", "--verify", "--negative-test"])
    print("\n[ALL VERIFICATION GATES PASSED]")


if __name__ == "__main__":
    main()
