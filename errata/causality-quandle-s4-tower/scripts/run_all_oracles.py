#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Build, Execute, and Differentially Cross-Check ALL 9 Polyglot & Companion Verification Engines:
  1. Safe Rust (`#![forbid(unsafe_code)]`, `cargo test`, `cargo clippy -- -D warnings`, release run)
  2. Zig (`-O ReleaseFast`)
  3. ISO C11 (`-std=c11 -O2 -Wall -Wextra -Werror`) + Hand-Written x86-64 NASM Assembly + 6/6 Mutation Kill
  4. C++20 (`-std=c++20 -O3 -Wall -Wextra -Werror`) Small-Group Derived-Series & [G'',G] Census
  5. Eshkol (`eshkol-run.exe`) Native Functional Verifier
  6. Python Exact Reference Oracle (arbitrary precision & combinatorics)
  7. Moonlab WASM 1.2.1 Classical State-Vector Companion (strictly outside Lean trust base)
  8. QGTL `differential_geometry.c` Classical Fubini-Study Companion (strictly outside Lean trust base)
  9. QRNG `quantum_rng.c` Classical Seeded Mixer 100k Stress Companion (strictly outside Lean trust base)
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ORACLES_DIR = ROOT / "oracles"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

TOOL_PATHS = [
    r"C:\Users\Alexa\.cargo\bin",
    r"C:\Tools\zig",
    r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Links",
    r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Packages\BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe\mingw64\bin",
    r"Z:\Tools\eshkol\current\bin",
    r"Z:\Tools\cuda-12.9-redist\bin",
    r"Z:\Tools\LLVM-21\bin",
    r"C:\Program Files\nodejs",
]


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    prefix = os.pathsep.join(d for d in TOOL_PATHS if os.path.isdir(d))
    env["PATH"] = prefix + os.pathsep + env.get("PATH", "")
    return env


def run(cmd: list[str], cwd: Path, env: dict[str, str], timeout: int = 180) -> tuple[int, str, str, float]:
    exe = shutil.which(cmd[0], path=env["PATH"]) or cmd[0]
    t0 = time.perf_counter()
    p = subprocess.run([exe, *cmd[1:]], cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr, round(time.perf_counter() - t0, 3)


def main() -> int:
    env = make_env()
    summary: dict = {"engines": {}, "differential_checks": {}, "all_passed": False}

    # --- 1. Safe Rust ---
    rust_dir = ORACLES_DIR / "rust-causality"
    rc_t, _, err_t, dt_t = run(["cargo", "test", "--quiet"], rust_dir, env)
    rc_c, _, err_c, dt_c = run(["cargo", "clippy", "--all-targets", "--quiet", "--", "-D", "warnings"], rust_dir, env)
    rc_b, _, err_b, dt_b = run(["cargo", "build", "--release", "--quiet"], rust_dir, env)
    rust_exe = rust_dir / "target" / "release" / "rust-causality.exe"
    rust_json_p = RESULTS_DIR / "rust_oracle.json"
    rc_r, out_r, err_r, dt_r = run([str(rust_exe), str(rust_json_p)], rust_dir, env) if rc_b == 0 else (1, "", err_b, 0.0)
    rust_data = json.loads(rust_json_p.read_text(encoding="utf-8")) if rc_r == 0 and rust_json_p.exists() else {}
    summary["engines"]["rust"] = {
        "passed": rc_t == 0 and rc_c == 0 and rc_b == 0 and rc_r == 0,
        "test_s": dt_t, "clippy_s": dt_c, "build_s": dt_b, "run_s": dt_r,
        "err": (err_t + err_c + err_b + err_r)[-300:],
    }
    print(f"[1/9] Safe Rust (test+clippy+release): passed={summary['engines']['rust']['passed']} ({dt_r}s run)")

    with tempfile.TemporaryDirectory(prefix="lts_oracles_bin_") as tmpdir:
        tmp = Path(tmpdir)

        # --- 2. Zig ---
        zig_src = ORACLES_DIR / "zig-causality" / "src" / "main.zig"
        zig_exe = tmp / "zig_causality.exe"
        rc_zb, _, err_zb, dt_zb = run(["zig", "build-exe", str(zig_src), "-O", "ReleaseFast", f"-femit-bin={zig_exe}"], tmp, env)
        rc_zr, out_zr, err_zr, dt_zr = run([str(zig_exe)], tmp, env) if rc_zb == 0 else (1, "", err_zb, 0.0)
        zig_data = json.loads(out_zr) if rc_zr == 0 else {}
        if zig_data:
            (RESULTS_DIR / "zig_oracle.json").write_text(out_zr, encoding="utf-8")
        summary["engines"]["zig"] = {"passed": rc_zb == 0 and rc_zr == 0, "build_s": dt_zb, "run_s": dt_zr, "err": (err_zb + err_zr)[-300:]}
        print(f"[2/9] Zig (-O ReleaseFast): passed={summary['engines']['zig']['passed']} ({dt_zr}s run)")

        # --- 3. ISO C11 + x86-64 NASM Assembly + 6/6 Mutation Kill ---
        casm_dir = ORACLES_DIR / "c-asm-kernel"
        asm_obj = tmp / "quandle_asm.obj"
        casm_exe = tmp / "c_asm_oracle.exe"
        rc_n, _, err_n, dt_n = run(["nasm", "-f", "win64", str(casm_dir / "quandle_asm.asm"), "-o", str(asm_obj)], tmp, env)
        rc_g, _, err_g, dt_g = run(["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(casm_dir / "main.c"), str(asm_obj), "-o", str(casm_exe)], tmp, env)
        rc_cr, out_cr, err_cr, dt_cr = run([str(casm_exe)], tmp, env) if rc_n == 0 and rc_g == 0 else (1, "", err_n + err_g, 0.0)
        casm_data = json.loads(out_cr) if rc_cr == 0 else {}
        if casm_data:
            (RESULTS_DIR / "c_asm_oracle.json").write_text(out_cr, encoding="utf-8")
        rc_mut, out_mut, err_mut, dt_mut = run([sys.executable, str(ROOT / "scripts" / "mutation_check.py")], ROOT, env)
        summary["engines"]["c11_x86_64_nasm"] = {
            "passed": rc_n == 0 and rc_g == 0 and rc_cr == 0 and rc_mut == 0,
            "run_s": dt_cr, "mutation_s": dt_mut, "mutants_6_of_6_killed": rc_mut == 0,
            "err": (err_n + err_g + err_cr + err_mut)[-300:],
        }
        print(f"[3/9] ISO C11 + x86-64 NASM ASM + 6/6 Mutation Kill: passed={summary['engines']['c11_x86_64_nasm']['passed']}")

        # --- 4. C++20 Derived-Series Census ---
        cpp_exe = tmp / "cpp20_group.exe"
        rc_pb, _, err_pb, dt_pb = run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", str(ORACLES_DIR / "cpp20-group" / "main.cpp"), "-o", str(cpp_exe)], tmp, env)
        rc_pr, out_pr, err_pr, dt_pr = run([str(cpp_exe)], tmp, env) if rc_pb == 0 else (1, "", err_pb, 0.0)
        cpp_data = json.loads(out_pr) if rc_pr == 0 else {}
        if cpp_data:
            (RESULTS_DIR / "cpp20_oracle.json").write_text(out_pr, encoding="utf-8")
        summary["engines"]["cpp20"] = {"passed": rc_pb == 0 and rc_pr == 0, "build_s": dt_pb, "run_s": dt_pr, "err": (err_pb + err_pr)[-300:]}
        print(f"[4/9] C++20 Derived-Series Census: passed={summary['engines']['cpp20']['passed']} ({dt_pr}s run)")

        # --- 5. Eshkol ---
        esk_file = ORACLES_DIR / "eshkol" / "verify_causality.esk"
        rc_e, out_e, err_e, dt_e = run(["eshkol-run", "-r", str(esk_file)], ORACLES_DIR / "eshkol", env)
        # Extract JSON block from eshkol-run output
        esk_data = {}
        if rc_e == 0 and "{" in out_e:
            jtxt = out_e[out_e.index("{"): out_e.rindex("}") + 1]
            esk_data = json.loads(jtxt)
            (RESULTS_DIR / "eshkol_oracle.json").write_text(json.dumps(esk_data, indent=2) + "\n", encoding="utf-8")
        summary["engines"]["eshkol"] = {"passed": rc_e == 0 and bool(esk_data), "run_s": dt_e, "err": err_e[-300:]}
        print(f"[5/9] Eshkol Native Verifier: passed={summary['engines']['eshkol']['passed']} ({dt_e}s run)")

        # --- 6. Python Exact Reference Oracle ---
        py_json_p = RESULTS_DIR / "python_oracle.json"
        rc_py, out_py, err_py, dt_py = run([sys.executable, str(ORACLES_DIR / "python_exact_oracle.py"), str(py_json_p)], ROOT, env)
        py_data = json.loads(py_json_p.read_text(encoding="utf-8")) if rc_py == 0 and py_json_p.exists() else {}
        summary["engines"]["python_exact"] = {"passed": rc_py == 0 and bool(py_data), "run_s": dt_py, "err": err_py[-300:]}
        print(f"[6/9] Python Exact Reference Oracle: passed={summary['engines']['python_exact']['passed']} ({dt_py}s run)")

        # --- 7. Moonlab WASM 1.2.1 Classical Companion ---
        rc_m, out_m, err_m, dt_m = run(["node", str(ORACLES_DIR / "companions" / "moonlab_quandle_braid.cjs")], ROOT, env)
        moon_data = json.loads(out_m) if rc_m == 0 and out_m.strip().startswith("{") else {}
        if moon_data:
            (RESULTS_DIR / "moonlab_companion.json").write_text(out_m, encoding="utf-8")
        summary["engines"]["moonlab_companion"] = {
            "passed": rc_m == 0 and moon_data.get("entangling_contrast_detected") is True and moon_data.get("ybe_violations_s4_tetra_q4") == 0,
            "classical_companion_only": True, "run_s": dt_m, "err": err_m[-300:],
        }
        print(f"[7/9] Moonlab WASM Companion: passed={summary['engines']['moonlab_companion']['passed']} ({dt_m}s run)")

        # --- 8. QGTL Classical Companion ---
        qgtl_exe = tmp / "qgtl_companion.exe"
        qgtl_inc = ROOT / "third_party" / "qgtl" / "include"
        qgtl_stub = ROOT / "third_party" / "qgtl" / "stub"
        qgtl_src = ROOT / "third_party" / "qgtl" / "src" / "quantum_geometric" / "distributed" / "differential_geometry.c"
        rc_qb, _, err_qb, dt_qb = run(
            ["gcc", "-O2", f"-I{qgtl_inc}", f"-I{qgtl_stub}",
             str(ORACLES_DIR / "companions" / "qgtl_simplex_curvature.c"), str(qgtl_src),
             "-lm", "-o", str(qgtl_exe)],
            tmp, env,
        )
        rc_qr, out_qr, err_qr, dt_qr = run([str(qgtl_exe)], tmp, env) if rc_qb == 0 else (1, "", err_qb, 0.0)
        qgtl_data = json.loads(out_qr) if rc_qr == 0 and out_qr.strip().startswith("{") else {}
        if qgtl_data:
            (RESULTS_DIR / "qgtl_companion.json").write_text(out_qr, encoding="utf-8")
        summary["engines"]["qgtl_companion"] = {
            "passed": rc_qb == 0 and rc_qr == 0 and qgtl_data.get("metric_separation_confirmed") is True,
            "classical_companion_only": True, "run_s": dt_qr, "err": (err_qb + err_qr)[-300:],
        }
        print(f"[8/9] QGTL Differential-Geometry Companion: passed={summary['engines']['qgtl_companion']['passed']} ({dt_qr}s run)")

        # --- 9. QRNG Classical Seeded Mixer 100k Stress Companion ---
        qrng_exe = tmp / "qrng_companion.exe"
        qrng_inc = ROOT / "third_party" / "quantum_rng" / "src"
        qrng_src = qrng_inc / "quantum_rng" / "quantum_rng.c"
        rc_rb, _, err_rb, dt_rb = run(
            ["gcc", "-O2", f"-I{qrng_inc}",
             str(ORACLES_DIR / "companions" / "qrng_stress_audit.c"), str(qrng_src),
             "-lm", "-o", str(qrng_exe)],
            tmp, env,
        )
        rc_rr, out_rr, err_rr, dt_rr = run([str(qrng_exe)], tmp, env) if rc_rb == 0 else (1, "", err_rb, 0.0)
        qrng_data = json.loads(out_rr) if rc_rr == 0 and out_rr.strip().startswith("{") else {}
        if qrng_data:
            (RESULTS_DIR / "qrng_companion.json").write_text(out_rr, encoding="utf-8")
        summary["engines"]["qrng_companion"] = {
            "passed": rc_rb == 0 and rc_rr == 0 and qrng_data.get("counterexamples_found") == 0 and qrng_data.get("total_trials") == 100000,
            "classical_companion_only": True, "run_s": dt_rr, "err": (err_rb + err_rr)[-300:],
        }
        print(f"[9/9] QRNG 100k Mixer Stress Companion: passed={summary['engines']['qrng_companion']['passed']} ({dt_rr}s run)")

    # --- Differential Cross-Check Across ALL 6 Core Engines ---
    expected_d3_9 = [66, 224, 220, 528, 518, 1024, 1008]
    expected_s4 = [1032, 5352, 74472, 1180392, 18875112]
    diff = {
        "dihedral_d3_to_d9_agree_across_rust_zig_casm_eshkol_python": (
            rust_data.get("dihedral_d3_to_d9") == expected_d3_9
            and zig_data.get("dihedral_d3_to_d9") == expected_d3_9
            and casm_data.get("dihedral_d3_to_d9") == expected_d3_9
            and esk_data.get("dihedral_d3_to_d9") == expected_d3_9
            and py_data.get("dihedral_d3_to_d9") == expected_d3_9
        ),
        "s4_tower_l0_l4_agree_across_rust_zig_casm_eshkol_python": (
            rust_data.get("s4", {}).get("tower_l0_l4") == expected_s4
            and zig_data.get("s4", {}).get("tower_l0_l4") == expected_s4
            and casm_data.get("s4_tower_l0_l4_asm") == expected_s4
            and esk_data.get("s4_tower_l0_l4") == expected_s4
            and py_data.get("s4", {}).get("tower_l0_l4") == expected_s4
        ),
        "sl23_1824_agree_across_rust_zig_cpp20": (
            rust_data.get("sl23", {}).get("hh_count") == 1824
            and zig_data.get("sl23_hh_count") == 1824
            and any(g["name"] == "SL(2,3)" and g["hh_count"] == 1824 and g["central_by_metabelian"] and not g["clasp_branches"]
                    for g in cpp_data.get("groups", []))
        ),
        "skewes_offset_failures_agree_rust_python": (
            rust_data.get("skewes_n_to_10000", {}).get("offset_Li_failures") == [2, 3, 4, 5, 7]
            and py_data.get("skewes", {}).get("offset_Li_failures_2_to_2000") == [2, 3, 4, 5, 7]
        ),
    }
    summary["differential_checks"] = diff
    summary["all_passed"] = (
        all(e["passed"] for e in summary["engines"].values())
        and all(diff.values())
    )
    (RESULTS_DIR / "all_oracles_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== ALL 9 POLYGLOT & COMPANION ENGINES + DIFFERENTIAL CHECKS: {'PASS' if summary['all_passed'] else 'FAIL'} ===")
    return 0 if summary["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
