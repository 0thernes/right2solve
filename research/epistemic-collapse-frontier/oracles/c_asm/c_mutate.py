"""
Mutation Testing Suite for the ISO C11 Oracle (`oracles/c_asm/verify_epistemic.c`).
Injects 6 targeted domain-critical mutants (1 per link + 1 consensus-digest mutant) and
verifies that the compiled C11 test oracle KILLS 100% (6/6) of them.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SRC = HERE / "verify_epistemic.c"
ZIG = r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Links\zig.exe"

MUTANTS = [
    ("M1_link1_rank_count", "full_rank_3x3 != 174ULL", "full_rank_3x3 != 175ULL"),
    ("M2_link2_wrong_sign_a0", "p5_neg(p5_mul(q_acc, u))", "p5_mul(q_acc, u)"),
    ("M3_link3_wrong_target_zsqrt2", "Z2 target = {4, 3};", "Z2 target = {4, 4};"),
    ("M4_link4_off_by_one_peak", "int64_t j_true = (i + 1 + N) / 2;", "int64_t j_true = (i - 1 + N) / 2;"),
    ("M5_link5_disable_char_mode", "else if (ch == 2) { p_chr = 1; p_dash = 0; }", "else if (ch == 99) { p_chr = 1; p_dash = 0; }"),
    ("M6_link5_ledger_corrupt", "rows != 42934ULL", "rows != 42935ULL"),
]


def main() -> int:
    base_src = SRC.read_text(encoding="utf-8")
    killed = 0
    results = []
    zig_exe = ZIG if pathlib.Path(ZIG).exists() else (shutil.which("zig") or "zig")

    with tempfile.TemporaryDirectory() as td:
        td_path = pathlib.Path(td)
        for name, old, new in MUTANTS:
            assert old in base_src, f"Mutant anchor not found: {old}"
            mut_src = base_src.replace(old, new, 1)
            c_file = td_path / f"{name}.c"
            exe_file = td_path / f"{name}.exe"
            c_file.write_text(mut_src, encoding="utf-8")
            cc = subprocess.run(
                [zig_exe, "cc", "-std=c11", "-O1", str(c_file), "-o", str(exe_file)],
                capture_output=True,
                text=True,
            )
            if cc.returncode != 0:
                is_killed = True
                reason = "compile_error"
            else:
                run = subprocess.run([str(exe_file)], capture_output=True, text=True, timeout=30)
                is_killed = run.returncode != 0
                reason = f"exit_{run.returncode}"
            if is_killed:
                killed += 1
            results.append({"mutant": name, "killed": is_killed, "reason": reason})

    out = {
        "engine": "c11_mutation_suite",
        "mutants_total": len(MUTANTS),
        "mutants_killed": killed,
        "all_killed": killed == len(MUTANTS),
        "cases": results,
    }
    print(json.dumps(out))
    return 0 if out["all_killed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
