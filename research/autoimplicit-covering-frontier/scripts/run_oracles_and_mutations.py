#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""6-Engine Polyglot Differential Oracle Runner & 6-Mutant Kill Gate.

Compiles and runs 6 completely independent engines across 5 native toolchains + Python:
  1. Python 3 exact reference (`oracles/oracle_py.py`)
  2. ISO C11 strict (`gcc -std=c11 -Wall -Wextra -Werror -O2`)
  3. ISO C++20 strict (`g++ -std=c++20 -Wall -Wextra -Werror -O2`)
  4. Zig native (`zig build-exe -O ReleaseFast`)
  5. Safe Rust `#![forbid(unsafe_code)]` (`rustc -O`)
  6. Hand-written x86-64 NASM Assembly (`nasm -f win64` + `gcc -std=c11`)

Checks bit-exact FNV-1a64 parity across all 6 engines, then injects 6 targeted mutations
(2 in C11, 2 in x86-64 NASM ASM, 2 in Safe Rust) into isolated temp builds to prove the
differential FNV-1a64 gate kills 6/6 mutants.
"""

from __future__ import annotations

import json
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


def run_cmd(args: list[str], cwd: Path) -> tuple[int, float, str, str]:
    t0 = time.time()
    p = subprocess.run(args, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, round(time.time() - t0, 3), p.stdout, p.stderr


def main() -> None:
    report: dict = {"engines": {}, "mutations": [], "overall_pass": False}
    failed = False

    with tempfile.TemporaryDirectory(prefix="r2s_oracles_") as tmp_s:
        tmp = Path(tmp_s)

        # 1. Python reference (also saves full series JSON for publication figures)
        rc, dt, out, err = run_cmd([sys.executable, str(ORACLES_DIR / "oracle_py.py"), "--save-series"], ROOT)
        if rc != 0:
            print("Python oracle failed:", err, file=sys.stderr)
            sys.exit(1)
        py_data = json.loads(out.strip().splitlines()[-1])
        ref_digest = py_data["digest_fnv1a64"]
        report["reference_digest_fnv1a64"] = ref_digest
        report["workload_summary"] = {
            "erdos689": py_data["erdos689"],
            "erdos222": py_data["erdos222"],
            "bilinear": py_data["bilinear"],
        }
        report["engines"]["python"] = {"pass": True, "elapsed_s": dt, "digest_fnv1a64": ref_digest}
        print(f"[Oracle 1/6] python         : digest={ref_digest} ({dt}s)", flush=True)

        # 2. ISO C11
        c_exe = tmp / "oracle_c.exe"
        rc, dt_c, _, err_c = run_cmd(
            ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", str(ORACLES_DIR / "oracle_c.c"), "-o", str(c_exe)],
            tmp,
        )
        if rc != 0:
            print("C11 compile failed:", err_c, file=sys.stderr)
            failed = True
        else:
            rc, dt, out, err = run_cmd([str(c_exe)], tmp)
            d = json.loads(out.strip()) if rc == 0 else {}
            ok = rc == 0 and d.get("digest_fnv1a64") == ref_digest
            report["engines"]["c11"] = {"pass": ok, "compile_s": dt_c, "run_s": dt, "digest_fnv1a64": d.get("digest_fnv1a64")}
            print(f"[Oracle 2/6] iso_c11        : digest={d.get('digest_fnv1a64')} parity={ok} ({dt}s)", flush=True)
            if not ok:
                failed = True

        # 3. ISO C++20
        cpp_exe = tmp / "oracle_cpp.exe"
        rc, dt_c, _, err_c = run_cmd(
            ["g++", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-O2", str(ORACLES_DIR / "oracle_cpp.cpp"), "-o", str(cpp_exe)],
            tmp,
        )
        if rc != 0:
            print("C++20 compile failed:", err_c, file=sys.stderr)
            failed = True
        else:
            rc, dt, out, err = run_cmd([str(cpp_exe)], tmp)
            d = json.loads(out.strip()) if rc == 0 else {}
            ok = rc == 0 and d.get("digest_fnv1a64") == ref_digest
            report["engines"]["cpp20"] = {"pass": ok, "compile_s": dt_c, "run_s": dt, "digest_fnv1a64": d.get("digest_fnv1a64")}
            print(f"[Oracle 3/6] iso_cpp20      : digest={d.get('digest_fnv1a64')} parity={ok} ({dt}s)", flush=True)
            if not ok:
                failed = True

        # 4. Zig native
        zig_exe = tmp / "oracle_zig.exe"
        rc, dt_c, _, err_c = run_cmd(
            ["zig", "build-exe", "-lc", "-O", "ReleaseFast", str(ORACLES_DIR / "oracle_zig.zig"), f"-femit-bin={zig_exe}"],
            tmp,
        )
        if rc != 0:
            print("Zig compile failed:", err_c, file=sys.stderr)
            failed = True
        else:
            rc, dt, out, err = run_cmd([str(zig_exe)], tmp)
            d = json.loads(out.strip()) if rc == 0 else {}
            ok = rc == 0 and d.get("digest_fnv1a64") == ref_digest
            report["engines"]["zig"] = {"pass": ok, "compile_s": dt_c, "run_s": dt, "digest_fnv1a64": d.get("digest_fnv1a64")}
            print(f"[Oracle 4/6] zig            : digest={d.get('digest_fnv1a64')} parity={ok} ({dt}s)", flush=True)
            if not ok:
                failed = True

        # 5. Safe Rust (#![forbid(unsafe_code)])
        rs_exe = tmp / "oracle_rust.exe"
        rc, dt_c, _, err_c = run_cmd(
            ["rustc", "-O", str(ORACLES_DIR / "oracle_rust" / "src" / "main.rs"), "-o", str(rs_exe)],
            tmp,
        )
        if rc != 0:
            print("Rust compile failed:", err_c, file=sys.stderr)
            failed = True
        else:
            rc, dt, out, err = run_cmd([str(rs_exe)], tmp)
            d = json.loads(out.strip()) if rc == 0 else {}
            ok = rc == 0 and d.get("digest_fnv1a64") == ref_digest
            report["engines"]["rust_safe"] = {"pass": ok, "compile_s": dt_c, "run_s": dt, "digest_fnv1a64": d.get("digest_fnv1a64")}
            print(f"[Oracle 5/6] rust_safe      : digest={d.get('digest_fnv1a64')} parity={ok} ({dt}s)", flush=True)
            if not ok:
                failed = True

        # 6. Hand-written x86-64 NASM Assembly + C11 driver
        asm_obj = tmp / "erdos689_kernel.obj"
        asm_exe = tmp / "oracle_asm.exe"
        rc1, dt_a, _, err_a = run_cmd(
            ["nasm", "-f", "win64", str(ORACLES_DIR / "asm_x64" / "erdos689_kernel.asm"), "-o", str(asm_obj)],
            tmp,
        )
        rc2, dt_l, _, err_l = (
            run_cmd(
                ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", str(ORACLES_DIR / "asm_x64" / "asm_driver.c"), str(asm_obj), "-o", str(asm_exe)],
                tmp,
            )
            if rc1 == 0
            else (rc1, 0.0, "", err_a)
        )
        if rc1 != 0 or rc2 != 0:
            print("ASM compile failed:", err_a, err_l, file=sys.stderr)
            failed = True
        else:
            rc, dt, out, err = run_cmd([str(asm_exe)], tmp)
            d = json.loads(out.strip()) if rc == 0 else {}
            ok = rc == 0 and d.get("digest_fnv1a64") == ref_digest
            report["engines"]["x86_64_nasm_asm"] = {"pass": ok, "compile_s": round(dt_a + dt_l, 3), "run_s": dt, "digest_fnv1a64": d.get("digest_fnv1a64")}
            print(f"[Oracle 6/6] x86_64_nasm    : digest={d.get('digest_fnv1a64')} parity={ok} ({dt}s)", flush=True)
            if not ok:
                failed = True

        # Mutation Testing Gate (6/6 killed across C11, x86-64 ASM, Safe Rust)
        c_src = (ORACLES_DIR / "oracle_c.c").read_text(encoding="utf-8")
        asm_src = (ORACLES_DIR / "asm_x64" / "erdos689_kernel.asm").read_text(encoding="utf-8")
        rs_src = (ORACLES_DIR / "oracle_rust" / "src" / "main.rs").read_text(encoding="utf-8")

        mutants = [
            ("M1_c11_cap_off_by_one", "c", c_src.replace("uint32_t c = (n + p - 1U) / p;", "uint32_t c = (n + p) / p;", 1)),
            ("M2_c11_laderman_sign_flip", "c", c_src.replace("{ 1, 1, 1,-1,-1, 0, 0,-1,-1},", "{ 1, 1, 1, 1,-1, 0, 0,-1,-1},", 1)),
            ("M3_asm_fnv_prime_perturb", "asm", asm_src.replace("1099511628211", "1099511628213", 1)),
            ("M4_asm_sliding_cmov_bug", "asm", asm_src.replace("cmova r11d, eax", "cmovb r11d, eax", 1)),
            ("M5_rust_cap_clamp_3", "rust", rs_src.replace("if c >= 2 { 2 } else { c as u8 }", "if c >= 3 { 3 } else { c as u8 }", 1)),
            ("M6_rust_bc_bound_flip", "rust", rs_src.replace("d2 * d2 <= 64 * n", "d2 * d2 < 16 * n", 1)),
        ]

        killed_all = True
        for name, kind, mutated in mutants:
            if kind == "c":
                mf = tmp / f"{name}.c"
                me = tmp / f"{name}.exe"
                mf.write_text(mutated, encoding="utf-8")
                rc, _, _, _ = run_cmd(["gcc", "-std=c11", "-O2", str(mf), "-o", str(me)], tmp)
            elif kind == "asm":
                mf = tmp / f"{name}.asm"
                mo = tmp / f"{name}.obj"
                me = tmp / f"{name}.exe"
                mf.write_text(mutated, encoding="utf-8")
                rc1, _, _, _ = run_cmd(["nasm", "-f", "win64", str(mf), "-o", str(mo)], tmp)
                rc = run_cmd(["gcc", "-std=c11", "-O2", str(ORACLES_DIR / "asm_x64" / "asm_driver.c"), str(mo), "-o", str(me)], tmp)[0] if rc1 == 0 else rc1
            else:
                mf = tmp / f"{name}.rs"
                me = tmp / f"{name}.exe"
                mf.write_text(mutated, encoding="utf-8")
                rc, _, _, _ = run_cmd(["rustc", "-O", str(mf), "-o", str(me)], tmp)

            if rc != 0:
                killed = True
                reason = "compile_error"
                got_digest = None
            else:
                rc_r, _, out_r, _ = run_cmd([str(me)], tmp)
                got_digest = None
                if out_r.strip().startswith("{"):
                    try:
                        got_digest = json.loads(out_r.strip().splitlines()[-1]).get("digest_fnv1a64")
                    except Exception:
                        pass
                killed = (rc_r != 0) or (got_digest != ref_digest)
                reason = f"rc={rc_r}, digest_changed={got_digest != ref_digest}"

            report["mutations"].append({"name": name, "kind": kind, "killed": killed, "reason": reason, "mutated_digest": got_digest})
            print(f"[Mutant] {name:28s}: killed={killed} ({reason})", flush=True)
            if not killed:
                killed_all = False
                failed = True

        report["six_engines_bit_exact"] = all(v.get("pass") for v in report["engines"].values()) and len(report["engines"]) == 6
        report["mutations_killed"] = sum(1 for m in report["mutations"] if m["killed"])
        report["mutations_total"] = len(report["mutations"])
        report["overall_pass"] = (not failed) and report["six_engines_bit_exact"] and killed_all

    out_path = RESULTS_DIR / "polyglot_oracle_report.json"
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"\nWrote {out_path} (overall_pass={report['overall_pass']}, 6/6 parity={report['six_engines_bit_exact']}, mutants={report['mutations_killed']}/{report['mutations_total']})", flush=True)
    if not report["overall_pass"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
