#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Master Polyglot Native Verification Runner (Strictly Outside the Lean 4 Trust Base)."""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)
ESHKOL_BIN = Path(r"Z:\Tools\eshkol\current\bin\eshkol-run.EXE")


def write_json(path: Path, data: dict) -> None:
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(data, indent=2) + "\n")


def run_step(name: str, cmd: list[str], cwd: Path) -> tuple[int, float, str, str]:
    t0 = time.time()
    p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = round(time.time() - t0, 3)
    print(f"[{name}] rc={p.returncode} ({dt}s)", flush=True)
    if p.returncode != 0:
        print("  STDOUT:", p.stdout[-600:])
        print("  STDERR:", p.stderr[-600:])
    return p.returncode, dt, p.stdout, p.stderr


def main() -> None:
    summary: dict = {"oracles": {}}
    failed = False

    # 1. Safe Rust: test, clippy, release run (--max-n 35)
    rust_dir = ROOT / "oracles" / "rust-kaprekar"
    rc_t, dt_t, _, _ = run_step("Rust cargo test", ["cargo", "test", "--quiet"], rust_dir)
    rc_c, dt_c, _, _ = run_step("Rust cargo clippy", ["cargo", "clippy", "--all-targets", "--", "-D", "warnings"], rust_dir)
    rust_out = RESULTS_DIR / "rust_oracle.json"
    rc_r, dt_r, _, _ = run_step(
        "Rust release oracle (n=1..35)",
        ["cargo", "run", "--release", "--quiet", "--", "--max-n", "35", "--out", str(rust_out)],
        rust_dir,
    )
    ok_rust = (rc_t == 0 and rc_c == 0 and rc_r == 0 and rust_out.exists())
    summary["oracles"]["rust"] = {"pass": ok_rust, "test_s": dt_t, "clippy_s": dt_c, "run_s": dt_r}
    if not ok_rust:
        failed = True

    # 2. Zig oracle (n=1..28)
    zig_dir = ROOT / "oracles" / "zig-kaprekar"
    with tempfile.TemporaryDirectory() as td:
        zig_exe = Path(td) / "zig_kaprekar.exe"
        rc_zb, dt_zb, _, _ = run_step(
            "Zig build-exe",
            ["zig", "build-exe", "-O", "ReleaseFast", str(zig_dir / "src" / "main.zig"), f"-femit-bin={zig_exe}"],
            zig_dir,
        )
        ok_zig = False
        dt_zr = 0.0
        if rc_zb == 0:
            rc_zr, dt_zr, out_z, err_z = run_step("Zig run (n=1..28)", [str(zig_exe)], zig_dir)
            if rc_zr == 0:
                payload = out_z.strip() or err_z.strip()
                write_json(RESULTS_DIR / "zig_oracle.json", json.loads(payload))
                ok_zig = True
        summary["oracles"]["zig"] = {"pass": ok_zig, "build_s": dt_zb, "run_s": dt_zr}
        if not ok_zig:
            failed = True

    # 3. ISO C11 + x86-64 NASM Assembly + 6/6 Mutation Kill Harness
    rc_m, dt_m, _, _ = run_step("C11+ASM+6xMutation", [sys.executable, str(ROOT / "scripts" / "mutation_check.py")], ROOT)
    ok_casm = (rc_m == 0 and (RESULTS_DIR / "c_asm_oracle.json").exists() and (RESULTS_DIR / "mutation_report.json").exists())
    summary["oracles"]["c11_x86_64_asm"] = {"pass": ok_casm, "elapsed_s": dt_m}
    if not ok_casm:
        failed = True

    # 4. C++20 Homogeneous Lyapunov & Fiedler Spectral Oracle
    cpp_dir = ROOT / "oracles" / "cpp20-spectral"
    with tempfile.TemporaryDirectory() as td:
        cpp_exe = Path(td) / "cpp20_oracle.exe"
        rc_cb, dt_cb, _, _ = run_step(
            "C++20 compile",
            ["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", str(cpp_dir / "main.cpp"), "-o", str(cpp_exe)],
            cpp_dir,
        )
        ok_cpp = False
        dt_cr = 0.0
        if rc_cb == 0:
            rc_cr, dt_cr, out_c, _ = run_step("C++20 run (537k states + spectral)", [str(cpp_exe)], cpp_dir)
            if rc_cr == 0:
                write_json(RESULTS_DIR / "cpp20_oracle.json", json.loads(out_c))
                ok_cpp = True
        summary["oracles"]["cpp20"] = {"pass": ok_cpp, "build_s": dt_cb, "run_s": dt_cr}
        if not ok_cpp:
            failed = True

    # 5. Eshkol native oracle
    esk_script = ROOT / "oracles" / "eshkol" / "verify_kaprekar.esk"
    ok_esk = False
    dt_esk = 0.0
    if ESHKOL_BIN.exists():
        rc_e, dt_esk, out_e, _ = run_step("Eshkol native run", [str(ESHKOL_BIN), "-r", str(esk_script)], ROOT)
        kv = dict(re.findall(r"(ESHKOL_[A-Z0-9_]+)=([0-9]+)", out_e))
        ok_esk = (
            rc_e == 0
            and kv.get("ESHKOL_FIVE_CYCLE_PASS") == "54"
            and kv.get("ESHKOL_UNBAL3_PASS") == "27"
            and kv.get("ESHKOL_SEVEN_CYCLE_PASS") == "6"
            and kv.get("ESHKOL_FOUR_CYCLES_OK") == "1"
            and kv.get("ESHKOL_FIXED_POINTS_OK") == "1"
        )
        write_json(RESULTS_DIR / "eshkol_oracle.json", {
            "oracle": "eshkol-native-executed",
            "binary": str(ESHKOL_BIN),
            "rc": rc_e,
            "elapsed_s": dt_esk,
            "metrics": {k: int(v) for k, v in kv.items()},
            "all_passed": ok_esk,
        })
    else:
        print("[Eshkol] eshkol-run.EXE not found!")
    summary["oracles"]["eshkol"] = {"pass": ok_esk, "elapsed_s": dt_esk}
    if not ok_esk:
        failed = True

    # 6. Classical Third-Party Companion (third_party/quantum_rng, MIT)
    tp_src = ROOT / "oracles" / "third_party_companion" / "qrng_kaprekar_stress.c"
    qrng_dir = ROOT / "third_party" / "quantum_rng" / "src"
    with tempfile.TemporaryDirectory() as td:
        tp_exe = Path(td) / "qrng_stress.exe"
        rc_tb, dt_tb, _, _ = run_step(
            "Classical quantum_rng companion compile",
            [
                "gcc", "-std=c11", "-O2",
                "-DM_PI=3.14159265358979323846", "-DM_E=2.71828182845904523536",
                f"-I{qrng_dir / 'quantum_rng'}",
                f"-I{qrng_dir / 'common'}",
                str(tp_src),
                str(qrng_dir / "quantum_rng" / "quantum_rng.c"),
                "-lm", "-o", str(tp_exe),
            ],
            ROOT,
        )
        ok_tp = False
        dt_tr = 0.0
        if rc_tb == 0:
            rc_tr, dt_tr, out_tp, _ = run_step("Classical quantum_rng companion run (50k)", [str(tp_exe)], ROOT)
            if rc_tr == 0:
                write_json(RESULTS_DIR / "third_party_companion.json", json.loads(out_tp))
                ok_tp = True
        summary["oracles"]["classical_third_party_companion"] = {"pass": ok_tp, "build_s": dt_tb, "run_s": dt_tr}
        if not ok_tp:
            failed = True

    summary["all_passed"] = not failed
    write_json(RESULTS_DIR / "polyglot_summary.json", summary)
    print(f"\n=== POLYGLOT SUMMARY: all_passed={summary['all_passed']} ===", flush=True)
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
