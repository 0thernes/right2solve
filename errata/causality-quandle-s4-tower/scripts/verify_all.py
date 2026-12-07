#!/usr/bin/env python3
"""End-to-end reproducible verification orchestrator (just reproduce / just all)."""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
PY = sys.executable


def run_step(label: str, cmd: list[str]) -> None:
    print(f"\n=== [{label}] {' '.join(cmd)} ===")
    proc = subprocess.run(cmd, cwd=ROOT)
    if proc.returncode != 0:
        raise SystemExit(f"FAILED step [{label}] with exit code {proc.returncode}")


def main() -> int:
    run_step("1/7 Six-Kernel Lean 4.35.0 Verification", [PY, "scripts/verify_six_kernels.py"])
    run_step("2/7 README Verbatim Axiom Sync", [PY, "scripts/check_readme_axioms.py"])
    run_step("3/7 Nine Polyglot & Companion Engines + Mutation Check", [PY, "scripts/run_all_oracles.py"])
    run_step("4/7 Publication Figures & White Paper + Clean-Room arXiv", [PY, "scripts/build_paper.py"])
    run_step("5/7 Pytest Falsifiable/Property/Security Suite", [PY, "-m", "pytest", "tests/test_all.py", "-v"])
    run_step("6/7 3x1,000 Hardening Audit", [PY, "scripts/harden_3x1000.py"])
    run_step("7/7 Build Standard v1.2.0 Audit & Manifests", ["pwsh", "-File", "scripts/Audit-Repo.ps1"])
    print("\nALL 7 END-TO-END VERIFICATION STAGES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
