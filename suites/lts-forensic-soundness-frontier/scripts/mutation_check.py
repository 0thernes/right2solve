#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Automated 6/6 Mutation Kill Harness for the ISO C11 + x86-64 NASM Assembly Oracle."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
C_ASM_DIR = ROOT / "oracles" / "c-asm-kernel"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

MUTANT_DESCRIPTIONS = {
    1: "Corrupt adjRS[0] by +1 on (r=1, s=8)",
    2: "Decrement C[3] by 1 when positive",
    3: "Omit (r=1, s=1, c1=1) width-drop guard",
    4: "Inject illegal extra bridge edge (inl 6, inr 6) bypassing cut3",
    5: "Perturb 5-cycle seed T1(0,0) h4 by +1",
    6: "Force unbalanced 3-cycle seed (0,0,0) to h5 = h4 (balanced)",
}


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        obj_path = td_path / "kap_prefix_asm.obj"
        r_asm = subprocess.run(
            ["nasm", "-f", "win64", str(C_ASM_DIR / "kap_prefix_asm.asm"), "-o", str(obj_path)],
            capture_output=True, text=True,
        )
        if r_asm.returncode != 0:
            print("NASM assembly failed:", r_asm.stderr)
            sys.exit(1)

        base_exe = td_path / "kap_base.exe"
        r_cc = subprocess.run(
            ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DMUTANT_ID=0",
             str(C_ASM_DIR / "kap_c11_oracle.c"), str(obj_path), "-o", str(base_exe)],
            capture_output=True, text=True,
        )
        if r_cc.returncode != 0:
            print("GCC baseline compile failed:", r_cc.stderr)
            sys.exit(1)
        r_run = subprocess.run([str(base_exe)], capture_output=True, text=True)
        if r_run.returncode != 0:
            print("Baseline oracle failed:", r_run.stdout, r_run.stderr)
            sys.exit(1)
        baseline_json = json.loads(r_run.stdout)
        with open(RESULTS_DIR / "c_asm_oracle.json", "w", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(baseline_json, indent=2) + "\n")

        mutants_report = []
        killed = 0
        for mid, desc in MUTANT_DESCRIPTIONS.items():
            m_exe = td_path / f"kap_m{mid}.exe"
            rc_c = subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", f"-DMUTANT_ID={mid}",
                 str(C_ASM_DIR / "kap_c11_oracle.c"), str(obj_path), "-o", str(m_exe)],
                capture_output=True, text=True,
            )
            assert rc_c.returncode == 0, f"Mutant {mid} compile failed: {rc_c.stderr}"
            rc_r = subprocess.run([str(m_exe)], capture_output=True, text=True)
            is_killed = rc_r.returncode != 0
            if is_killed:
                killed += 1
            mutants_report.append({
                "mutant_id": mid,
                "description": desc,
                "exit_code": rc_r.returncode,
                "killed": is_killed,
            })
            print(f"  [Mutant {mid}] killed={is_killed} (rc={rc_r.returncode}) — {desc}", flush=True)

        summary = {
            "baseline_passed": True,
            "mutants_total": len(MUTANT_DESCRIPTIONS),
            "mutants_killed": killed,
            "kill_rate": killed / len(MUTANT_DESCRIPTIONS),
            "all_killed": killed == len(MUTANT_DESCRIPTIONS),
            "mutants": mutants_report,
        }
        with open(RESULTS_DIR / "mutation_report.json", "w", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(summary, indent=2) + "\n")
        print(f"Mutation summary: {killed}/{len(MUTANT_DESCRIPTIONS)} killed.", flush=True)
        if killed != len(MUTANT_DESCRIPTIONS):
            sys.exit(1)


if __name__ == "__main__":
    main()
