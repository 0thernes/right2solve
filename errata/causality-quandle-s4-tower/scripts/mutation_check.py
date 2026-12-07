#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

6/6 Surgical Mutation Kill Harness for the ISO C11 + x86-64 NASM Assembly kernel (`oracles/c-asm-kernel/`).
Applies 6 targeted mathematical / ABI mutations to temporary copies of `quandle_asm.asm` and `main.c`,
rebuilds each mutant with NASM + GCC (`-std=c11 -O2 -Wall -Wextra -Werror`), and verifies that ALL 6
mutants are killed (non-zero exit code) by the differential verification harness.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "oracles" / "c-asm-kernel"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

MINGW_BIN = r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Packages\BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe\mingw64\bin"


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    if os.path.isdir(MINGW_BIN):
        env["PATH"] = MINGW_BIN + os.pathsep + env.get("PATH", "")
    return env


MUTANTS = [
    ("M1_asm_odd_coeff_3_to_2", "quandle_asm.asm", "lea r8, [rdx + rdx*2]   ; 3*n^2", "lea r8, [rdx + rdx]     ; MUTANT 2*n^2"),
    ("M2_asm_even_shift_16_to_8", "quandle_asm.asm", "shl rcx, 4              ; 16*n", "shl rcx, 3              ; MUTANT 8*n"),
    ("M3_asm_commutes_flip_setne", "quandle_asm.asm", "sete al", "setne al ; MUTANT"),
    ("M4_asm_tower_base_16_to_8", "quandle_asm.asm", "shl rcx, 2          ; 4*m", "shl rcx, 1          ; MUTANT 2*m"),
    ("M5_asm_tower_const_744_to_745", "quandle_asm.asm", "add rax, 744", "add rax, 745 ; MUTANT"),
    ("M6_c_formula_odd_4n_to_5n", "main.c", "return n * n * n + 3ULL * n * n + 4ULL * n;", "return n * n * n + 3ULL * n * n + 5ULL * n;"),
]


def main() -> int:
    env = make_env()
    nasm = shutil.which("nasm", path=env["PATH"]) or "nasm"
    gcc = shutil.which("gcc", path=env["PATH"]) or "gcc"

    killed = 0
    details = []
    with tempfile.TemporaryDirectory(prefix="lts_mut_") as tmpdir:
        tmp = Path(tmpdir)
        orig_asm = (SRC_DIR / "quandle_asm.asm").read_text(encoding="utf-8")
        orig_c = (SRC_DIR / "main.c").read_text(encoding="utf-8")

        for name, target_file, old, new in MUTANTS:
            mdir = tmp / name
            mdir.mkdir()
            asm_txt = orig_asm
            c_txt = orig_c
            if target_file == "quandle_asm.asm":
                assert old in asm_txt, f"Pattern not found for {name}"
                asm_txt = asm_txt.replace(old, new, 1)
            else:
                assert old in c_txt, f"Pattern not found for {name}"
                c_txt = c_txt.replace(old, new, 1)

            asm_p = mdir / "quandle_asm.asm"
            c_p = mdir / "main.c"
            obj_p = mdir / "quandle_asm.obj"
            exe_p = mdir / "mutant.exe"
            asm_p.write_text(asm_txt, encoding="utf-8")
            c_p.write_text(c_txt, encoding="utf-8")

            r1 = subprocess.run([nasm, "-f", "win64", str(asm_p), "-o", str(obj_p)], env=env, capture_output=True, text=True)
            r2 = subprocess.run([gcc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(c_p), str(obj_p), "-o", str(exe_p)], env=env, capture_output=True, text=True)
            if r1.returncode != 0 or r2.returncode != 0:
                is_killed = True
                reason = f"compile_failed (nasm={r1.returncode}, gcc={r2.returncode})"
            else:
                r3 = subprocess.run([str(exe_p)], env=env, capture_output=True, text=True, timeout=30)
                is_killed = r3.returncode != 0
                reason = f"runtime_rc={r3.returncode}: {(r3.stderr or '').strip()[:120]}"
            if is_killed:
                killed += 1
            details.append({"mutant": name, "killed": is_killed, "reason": reason})
            print(f"  [{name}] killed={is_killed} ({reason})")

    report = {
        "total_mutants": len(MUTANTS),
        "killed": killed,
        "kill_rate_pct": round(100.0 * killed / len(MUTANTS), 2),
        "all_killed": killed == len(MUTANTS),
        "details": details,
    }
    (RESULTS_DIR / "mutation_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"=== MUTATION HARNESS: {killed}/{len(MUTANTS)} KILLED ===")
    return 0 if report["all_killed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
