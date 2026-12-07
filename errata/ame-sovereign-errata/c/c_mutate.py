#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Real mutation-testing suite for the ISO C11 oracle (`c/verify_lts.c`).

Injects 6 distinct single-point mathematical mutations into a temporary copy,
compiles each with `zig cc -std=c11 -O2 -Wall -Wextra -Werror`, runs it,
and verifies a 100% mutant kill rate (every mutant exits nonzero).
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "c" / "verify_lts.c"
OUT = ROOT / "results" / "c_mutation_report.json"

MUTANTS = [
    (
        "c4_eigvec_corrupt",
        "const int64_t vr[8] = {0, 1, 0, -1, 1, 0, -1, 0};",
        "const int64_t vr[8] = {0, 1, 0, -1, 2, 0, -1, 0};",
    ),
    (
        "w5_edge_drop",
        "{0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},",
        "{0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 4},",
    ),
    (
        "w5_purity_target",
        "if (perfect && scaled_purity == 512) cuts_ok++;",
        "if (perfect && scaled_purity == 511) cuts_ok++;",
    ),
    (
        "mo217457_det_flip",
        "const int64_t exp_d1[6] = {1, 16, 10, 1, 16, 10};",
        "const int64_t exp_d1[6] = {1, 16, 11, 1, 16, 10};",
    ),
    (
        "mo298064_count_flip",
        "count_sym3_mod(3, 1, 0) == 8 && count_sym3_mod(3, 1, 1) == 9",
        "count_sym3_mod(3, 1, 0) == 9 && count_sym3_mod(3, 1, 1) == 9",
    ),
    (
        "a357127_first_ce_flip",
        "first_p == 97 && first_g == 1261);",
        "first_p == 97 && first_g == 97);",
    ),
]


def main() -> int:
    base_src = SRC.read_text(encoding="utf-8")
    results = []
    killed = 0
    with tempfile.TemporaryDirectory(prefix="lts_cmut_") as td:
        td_path = Path(td)
        for name, old, new in MUTANTS:
            if old not in base_src:
                results.append({"mutant": name, "status": "PATTERN_MISSING", "killed": False})
                continue
            mut_c = td_path / f"{name}.c"
            mut_exe = td_path / f"{name}.exe"
            mut_c.write_text(base_src.replace(old, new, 1), encoding="utf-8")
            comp = subprocess.run(
                ["zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                 str(mut_c), "-lm", "-o", str(mut_exe)],
                capture_output=True, text=True, check=False,
            )
            if comp.returncode != 0:
                results.append({"mutant": name, "status": "COMPILE_KILLED", "killed": True})
                killed += 1
                continue
            run = subprocess.run([str(mut_exe)], capture_output=True, text=True, check=False)
            is_killed = run.returncode != 0
            if is_killed:
                killed += 1
            results.append({
                "mutant": name,
                "returncode": run.returncode,
                "killed": is_killed,
            })

    report = {
        "engine": "c11-mutation-suite",
        "total_mutants": len(MUTANTS),
        "killed_mutants": killed,
        "kill_rate": killed / len(MUTANTS),
        "all_killed": killed == len(MUTANTS),
        "mutants": results,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "engine": "c11-mutation-suite",
        "killed": killed,
        "total": len(MUTANTS),
        "all_killed": report["all_killed"],
    }))
    return 0 if report["all_killed"] else 1


if __name__ == "__main__":
    sys.exit(main())
