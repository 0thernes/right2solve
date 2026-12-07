#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master end-to-end verification driver for lts-spectral-errata-atlas."""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys

import jsonschema
import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent


def run_step(label: str, cmd: list[str], cwd: pathlib.Path = ROOT) -> None:
    print(f"\n==> [{label}] {' '.join(cmd)}")
    res = subprocess.run(cmd, cwd=str(cwd))
    if res.returncode != 0:
        raise SystemExit(f"FAILED [{label}] with exit code {res.returncode}")


def main() -> int:
    run_step("Example Quickstart", [sys.executable, "examples/quickstart.py"])
    run_step("Pytest Suite (Falsifiable / Negative / Property / Differential / Mutation)", [sys.executable, "-m", "pytest", "-v", "tests/test_all.py"])
    run_step("README Axiom Verbatim Lock Check", [sys.executable, "scripts/check_readme_axioms.py"])

    # Validate repo.yaml against repo-standard.schema.json
    print("\n==> [repo.yaml Schema Validation]")
    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    manifest = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
    jsonschema.validate(instance=manifest, schema=schema)
    print("PASS: repo.yaml validates cleanly against repo-standard.schema.json.")

    run_step("Build Standard v1.2.0 Audit (Audit-Repo.ps1)", ["pwsh", "-NoProfile", "-File", str(ROOT / "scripts" / "Audit-Repo.ps1"), "-Path", str(ROOT)])

    print("\nALL FAST VERIFICATION GATES PASSED! (Run `just lean` and `just oracles` for full 6-kernel + 9-engine rebuilds.)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
