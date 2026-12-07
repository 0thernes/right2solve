#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master end-to-end verification driver for lts-errata-ame-sovereign."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_step(label: str, cmd: list[str], cwd: Path = ROOT) -> bool:
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("PYTHON")}
    extra_bins = [
        r"C:\Users\Alexa\.elan\bin",
        r"C:\Users\Alexa\.local\bin",
        r"C:\Users\Alexa\.cargo\bin",
        r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Links",
        r"C:\Program Files\nodejs",
        r"Z:\Tools\eshkol\current\bin",
        r"Z:\Tools\lean-kernels",
    ]
    env["PATH"] = os.pathsep.join(extra_bins) + os.pathsep + env.get("PATH", "")
    exe = shutil.which(cmd[0], path=env["PATH"]) or cmd[0]
    res = subprocess.run([exe, *cmd[1:]], cwd=str(cwd), env=env, check=False)
    ok = res.returncode == 0
    print(f"[{'PASS' if ok else 'FAIL'}] {label} (rc={res.returncode})")
    return ok


def main() -> int:
    py = sys.executable
    py39 = r"C:\Users\Alexa\AppData\Local\Programs\Python\Python39\python.exe"
    pytest_bin = r"C:\Users\Alexa\AppData\Local\Programs\Python\Python39\Scripts\pytest.exe"
    if not Path(py39).exists():
        py39 = py
    if not Path(pytest_bin).exists():
        pytest_bin = "pytest"

    steps = [
        ("README #print axioms drift check", [py, "scripts/check_readme_axioms.py"]),
        ("11-engine polyglot & quantum stack", [py, "scripts/run_polyglot_stack.py"]),
        ("Pytest falsifiable & differential suite", [pytest_bin, "-v", "tests/test_all.py"]),
        ("3x1,000 indexed hardening suite", [py, "scripts/harden_3x1000.py"]),
    ]

    all_ok = True
    for label, cmd in steps:
        if not run_step(label, cmd):
            all_ok = False

    # Confirm pre-computed multi-kernel & Mathlib bridge reports are green
    for rep_name in ("six_kernels_report.json", "mathlib_bridge_report.json", "polyglot_stack_report.json"):
        rp = ROOT / "results" / rep_name
        ok = rp.exists() and bool(json.loads(rp.read_text(encoding="utf-8")).get("all_passed"))
        print(f"[{'PASS' if ok else 'FAIL'}] Report {rep_name} all_passed={ok}")
        if not ok:
            all_ok = False

    print(json.dumps({"master_verify_all_passed": all_ok}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
