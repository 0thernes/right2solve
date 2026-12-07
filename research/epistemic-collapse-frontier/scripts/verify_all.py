#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""End-to-end verification driver for `lts-epistemic-collapse-frontier`."""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
UV = r"C:\Users\Alexa\.local\bin\uv.exe"


def step(label: str, cmd: list[str]) -> None:
    print(f"\n=== {label} ===", flush=True)
    res = subprocess.run(cmd, cwd=str(ROOT), check=False)
    if res.returncode != 0:
        raise SystemExit(f"FAILED ({res.returncode}): {label}")


def main() -> int:
    py = sys.executable
    step("1. Refresh data/MANIFEST.sha256, LF-Only CHECKSUMS.sha256 & RFC 3161 TSA", [py, "scripts/generate_checksums_and_tsa.py"])
    step("2. Check README/Axioms/Oracle/Paper Sync", [py, "scripts/check_readme_axioms.py"])
    step("3. Run Quickstart Verification Summary", [py, "examples/quickstart.py"])
    step(
        "4. Run Pytest Falsifiable, Hypothesis, Patch, Checksum & Schema Suite",
        [UV, "run", "--no-project", "--with", "pytest", "--with", "hypothesis", "--with", "jsonschema", "--with", "pyyaml", "pytest", "-v"],
    )
    step("5. Run Build Standard v1.2.0 PowerShell Audit", ["pwsh", "-NoProfile", "-File", "scripts/Audit-Repo.ps1"])
    print("\nALL END-TO-END VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
