#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Controlled mutation testing harness (Build Standard B13).
Injects semantic mutants into a temporary copy of scripts/oracle_py.py and verifies
that our verification assertions kill 100% of mutants without modifying tracked files.
"""
from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ORACLE_SRC = REPO_ROOT / "scripts" / "oracle_py.py"

MUTANTS = [
    (
        "M1_e5_reintroduce_precedence_bug",
        "wrap = (j + (1 % n) != i) if buggy_precedence else ((j + 1) % n != i)",
        "wrap = (j + (1 % n) != i)",
    ),
    (
        "M2_e4_skip_gcd_check",
        "if math.gcd(x1, abs(x2)) == 1:",
        "if True:",
    ),
    (
        "M3_track_b_wrong_threshold_2q_minus_2",
        "thresh = (1 << 2) - 1",
        "thresh = (1 << 2) - 3",
    ),
    (
        "M4_e6_ignore_order_rank",
        "if rank_of[x] < rank_of[y]:",
        "if x < y:",
    ),
    (
        "M5_orient_sign_zero",
        "return 1 if cross > 0 else (-1 if cross < 0 else 0)",
        "return 0",
    ),
]


def load_module_from_code(name: str, code: str):
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8", newline="\n") as tf:
        tf.write(code)
        tpath = Path(tf.name)
    try:
        spec = importlib.util.spec_from_file_location(name, tpath)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        tpath.unlink(missing_ok=True)


def check_invariants(mod) -> None:
    rep = mod.compute_oracle_report()
    assert rep["e4_p1_b10"] == 1
    assert rep["e4_p2_b10"] == 128
    assert rep["e5_buggy_tri"] is False
    assert rep["e5_fixed_tri"] is True
    assert rep["e5_fixed_sq"] is True
    assert rep["e6_std_l0"] is True
    assert rep["e6_rev_l0"] is False
    assert rep["e6_phi_inv"] is False
    assert rep["track_b_profiles_total"] == 16
    assert rep["track_b_profiles_accepting"] == 11
    assert rep["track_b_mismatches"] == 0
    # Negative bowtie test
    bowtie = [(0, 0), (1, 1), (1, 0), (0, 1)]
    assert mod.check_polygon(bowtie, buggy_precedence=False) is False
    # Exact orient sign test
    assert mod.orient_exact((0, 0), (1, 0), (0, 1)) == 1


def main() -> int:
    base_src = ORACLE_SRC.read_text(encoding="utf-8")
    base_mod = load_module_from_code("oracle_base", base_src)
    check_invariants(base_mod)

    results = []
    killed = 0
    for mid, target, repl in MUTANTS:
        assert target in base_src, f"Mutant target not found: {mid}"
        mut_src = base_src.replace(target, repl, 1)
        mut_mod = load_module_from_code(f"oracle_{mid}", mut_src)
        status = "SURVIVED"
        try:
            check_invariants(mut_mod)
        except AssertionError:
            status = "KILLED"
            killed += 1
        results.append({"mutant": mid, "status": status})

    summary = {
        "total_mutants": len(MUTANTS),
        "killed": killed,
        "survived": len(MUTANTS) - killed,
        "kill_rate_percent": round(100.0 * killed / len(MUTANTS), 1),
        "details": results,
    }
    out_path = REPO_ROOT / "results" / "mutation_report.json"
    out_path.write_bytes((json.dumps(summary, indent=2) + "\n").encode("utf-8"))
    print(json.dumps(summary, indent=2))
    return 0 if killed == len(MUTANTS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
