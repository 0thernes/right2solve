#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Master 9-Engine Polyglot Cross-Verification Runner (Step 4 of LtsSpectralAtlas).

Builds and executes:
  1. Safe Rust (`#![forbid(unsafe_code)]`, cargo --release)
  2. Zero-dependency Zig (`zig build-exe -O ReleaseFast`)
  3. ISO C11 (`-std=c11 -Wall -Wextra -Werror -pedantic`) + Hand-written x86-64 NASM Assembly (`nasm -f win64`)
  4. ISO C++20 (`-std=c++20 -Wall -Wextra -Werror`, `__int128` Bareiss + extended C_2..C_7 Hurwitz)
  5. Exact Python (`fractions.Fraction` + arbitrary-precision `int`)
  6. Eshkol (`eshkol-run eshkol/atlas_verify.esk`)
  7. Tsotchke Moonlab WASM (`node stack/verify_moonlab.mjs`, `numerical_approximation`)
  8. Tsotchke QGTL C11 (`stack/verify_qgtl.c` linked with vendored `differential_geometry.c`, `numerical_approximation`)
  9. Tsotchke QRNG C11 (`stack/verify_qrng.c`, deterministic 64-bit mixer stress test, 120,000 trials)

Asserts 5-way BIT-EXACT FNV-1a 64-bit canonical digest agreement across Rust, Zig, C11+ASM, C++20, and Python!
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
RESULTS.mkdir(exist_ok=True)


def run(args: list[str], cwd: pathlib.Path = ROOT, timeout: int = 300) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        args, cwd=cwd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout
    )
    return proc.returncode, proc.stdout, proc.stderr, time.perf_counter() - t0


def find_eshkol() -> str | None:
    p = shutil.which("eshkol-run")
    if p:
        return p
    for cand in [
        pathlib.Path(r"Z:\Tools\eshkol\current\bin\eshkol-run.exe"),
        pathlib.Path(r"C:\Tools\eshkol\bin\eshkol-run.exe"),
    ]:
        if cand.exists():
            return str(cand)
    return None


def main() -> int:
    report: dict = {"version": "1.0.0", "engines": {}, "five_way_parity": {}}
    digests: dict[str, str] = {}

    # 1. NASM x86-64 Assembly + ISO C11
    print("[1/9] Building & running x86-64 NASM Assembly + ISO C11 (-Wall -Wextra -Werror -pedantic)...")
    nasm = shutil.which("nasm")
    gcc = shutil.which("gcc")
    assert nasm and gcc, f"nasm={nasm}, gcc={gcc}"
    rc, out, err, dt = run([nasm, "-f", "win64", "asm/spectral_kernels.asm", "-o", "asm/spectral_kernels.obj"])
    assert rc == 0, f"nasm failed:\n{out}\n{err}"
    rc, out, err, dt_c = run([
        gcc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic",
        "c/atlas_oracle.c", "asm/spectral_kernels.obj", "-o", "c/atlas_oracle.exe",
    ])
    assert rc == 0, f"gcc C11+ASM failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "c" / "atlas_oracle.exe")])
    assert rc == 0, f"atlas_oracle.exe failed:\n{out}\n{err}"
    c_json = json.loads(out)
    assert c_json["status"] == "PASS"
    c_json["seconds"] = round(dt_run, 4)
    report["engines"]["c11_x86_64_nasm"] = c_json
    digests["c11_x86_64_nasm"] = c_json["canonical_fnv1a64"]
    print(f"      PASS ({dt_run:.3f}s) -- digest={c_json['canonical_fnv1a64']}, asm_gf2={c_json['asm_gf2_matrices_cross_checked']}")

    # 2. ISO C++20
    print("[2/9] Building & running ISO C++20 (-Wall -Wextra -Werror)...")
    gxx = shutil.which("g++")
    assert gxx, "g++ not found"
    rc, out, err, _ = run([
        gxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
        "cpp/spectral_verifier.cpp", "-o", "cpp/spectral_verifier.exe",
    ])
    assert rc == 0, f"g++ failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "cpp" / "spectral_verifier.exe")])
    assert rc == 0, f"spectral_verifier.exe failed:\n{out}\n{err}"
    cpp_json = json.loads(out)
    assert cpp_json["status"] == "PASS"
    cpp_json["seconds"] = round(dt_run, 4)
    report["engines"]["cpp20"] = cpp_json
    digests["cpp20"] = cpp_json["canonical_fnv1a64"]
    print(f"      PASS ({dt_run:.3f}s) -- digest={cpp_json['canonical_fnv1a64']}, C6/C7 unstable={cpp_json['extended_c6_hurwitz_unstable']}/{cpp_json['extended_c7_hurwitz_unstable']}")

    # 3. Safe Rust (#![forbid(unsafe_code)])
    print("[3/9] Building & running Safe Rust (#![forbid(unsafe_code)])...")
    cargo = shutil.which("cargo")
    assert cargo, "cargo not found"
    rc, out, err, _ = run([cargo, "build", "--release"], cwd=ROOT / "rust")
    assert rc == 0, f"cargo build failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "rust" / "target" / "release" / "atlas_rust_oracle.exe")])
    assert rc == 0, f"atlas_rust_oracle.exe failed:\n{out}\n{err}"
    rs_json = json.loads(out)
    assert rs_json["status"] == "PASS"
    rs_json["seconds"] = round(dt_run, 4)
    report["engines"]["safe_rust"] = rs_json
    digests["safe_rust"] = rs_json["canonical_fnv1a64"]
    print(f"      PASS ({dt_run:.3f}s) -- digest={rs_json['canonical_fnv1a64']}, odd_q_cases={rs_json['odd_q_product_cases_verified']}")

    # 4. Zero-Dependency Zig
    print("[4/9] Building & running Zig (-O ReleaseFast)...")
    zig = shutil.which("zig")
    assert zig, "zig not found"
    rc, out, err, _ = run([zig, "build-exe", "-O", "ReleaseFast", "zig/src/main.zig", "-femit-bin=zig/atlas_zig_oracle.exe"])
    assert rc == 0, f"zig build failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "zig" / "atlas_zig_oracle.exe")])
    assert rc == 0, f"atlas_zig_oracle.exe failed:\n{out}\n{err}"
    zig_json = json.loads(out)
    assert zig_json["status"] == "PASS"
    zig_json["seconds"] = round(dt_run, 4)
    report["engines"]["zig"] = zig_json
    digests["zig"] = zig_json["canonical_fnv1a64"]
    print(f"      PASS ({dt_run:.3f}s) -- digest={zig_json['canonical_fnv1a64']}")

    # 5. Exact Python
    print("[5/9] Running Exact Python Reference Oracle (fractions.Fraction)...")
    rc, out, err, dt_run = run([sys.executable, "python/lts_oracle.py"])
    assert rc == 0, f"python oracle failed:\n{out}\n{err}"
    py_json = json.loads(out)
    assert py_json["status"] == "PASS"
    py_json["seconds"] = round(dt_run, 4)
    report["engines"]["python_exact"] = {k: v for k, v in py_json.items() if k != "sym_matrix_bias_table"}
    with open(RESULTS / "sym_matrix_bias_table.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(py_json["sym_matrix_bias_table"], indent=2) + "\n")
    digests["python_exact"] = py_json["canonical_fnv1a64"]
    print(f"      PASS ({dt_run:.3f}s) -- digest={py_json['canonical_fnv1a64']}")

    # Assert 5-way BIT-EXACT digest match!
    unique_digests = set(digests.values())
    assert len(unique_digests) == 1, f"CRITICAL PARITY MISMATCH across languages: {digests}"
    canonical_digest = next(iter(unique_digests))
    report["five_way_parity"] = {
        "status": "PASS",
        "engines_matched": list(digests.keys()),
        "canonical_fnv1a64": canonical_digest,
    }
    print(f"      >>> 5-WAY BIT-EXACT FNV-1a PARITY CONFIRMED: {canonical_digest} <<<")

    # 6. Eshkol (AOT native compiler `eshkol-run -o`)
    print("[6/9] Compiling & running Eshkol Exact-Integer Verifier...")
    eshkol = find_eshkol()
    assert eshkol, "eshkol-run not found"
    eshkol_exe = ROOT / "eshkol" / "atlas_eshkol.exe"
    rc, out_c, err_c, _ = run([eshkol, "eshkol/atlas_verify.esk", "-o", str(eshkol_exe)])
    assert rc == 0 and eshkol_exe.exists(), f"eshkol compile failed:\n{out_c}\n{err_c}"
    rc, out, err, dt_run = run([str(eshkol_exe)])
    assert rc == 0 and "ALL_PASS=1" in out, f"eshkol run failed:\n{out}\n{err}"
    with open(RESULTS / "eshkol_report.txt", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(out.replace("\r\n", "\n"))
    report["engines"]["eshkol"] = {
        "engine": "Eshkol (eshkol-run exact integer arithmetic)",
        "status": "PASS",
        "seconds": round(dt_run, 4),
        "stdout": out.strip(),
    }
    print(f"      PASS ({dt_run:.3f}s) -- ALL_PASS=1")

    # 7. Moonlab WASM (numerical_approximation)
    print("[7/9] Running Tsotchke Moonlab WASM Verifier...")
    node = shutil.which("node")
    assert node, "node not found"
    rc, out, err, dt_run = run([node, "stack/verify_moonlab.mjs"])
    assert rc == 0, f"moonlab failed:\n{out}\n{err}"
    ml_json = json.loads(out)
    assert ml_json["status"] == "PASS"
    ml_json["seconds"] = round(dt_run, 4)
    report["engines"]["moonlab_wasm"] = ml_json
    print(f"      PASS ({dt_run:.3f}s) -- max_fourier_residual={ml_json['max_fourier_residual']:.2e}")

    # 8. QGTL C11 (numerical_approximation)
    print("[8/9] Building & running Tsotchke QGTL C11 Verifier...")
    rc, out, err, _ = run([
        gcc, "-std=c11", "-O2", "-Wall", "-Wextra",
        "-Ithird_party/qgtl/include", "-Ithird_party/qgtl/stub",
        "stack/verify_qgtl.c",
        "third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c",
        "-lm", "-o", "stack/verify_qgtl.exe",
    ])
    assert rc == 0, f"gcc QGTL failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "stack" / "verify_qgtl.exe")])
    assert rc == 0, f"verify_qgtl.exe failed:\n{out}\n{err}"
    qgtl_json = json.loads(out)
    assert qgtl_json["status"] == "PASS"
    qgtl_json["seconds"] = round(dt_run, 4)
    report["engines"]["qgtl_c11"] = qgtl_json
    with open(RESULTS / "qgtl_receipt.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(qgtl_json, indent=2) + "\n")
    print(f"      PASS ({dt_run:.3f}s) -- c4_metric_err={qgtl_json['c4_trajectory_max_metric_error']:.2e}, mo172684_spd={qgtl_json['mo172684_calibration_cholesky_spd']}")

    # 9. QRNG C11 (deterministic 64-bit classical mixer stress test)
    print("[9/9] Building & running Tsotchke QRNG C11 Stress-Test Engine (120,000 trials)...")
    rc, out, err, _ = run([
        gcc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic",
        "stack/verify_qrng.c", "-o", "stack/verify_qrng.exe",
    ])
    assert rc == 0, f"gcc QRNG failed:\n{out}\n{err}"
    rc, out, err, dt_run = run([str(ROOT / "stack" / "verify_qrng.exe")])
    assert rc == 0, f"verify_qrng.exe failed:\n{out}\n{err}"
    qrng_json = json.loads(out)
    assert qrng_json["status"] == "PASS" and qrng_json["failures"] == 0
    qrng_json["seconds"] = round(dt_run, 4)
    report["engines"]["qrng_c11_mixer"] = qrng_json
    with open(RESULTS / "qrng_receipt.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(qrng_json, indent=2) + "\n")
    print(f"      PASS ({dt_run:.3f}s) -- {qrng_json['total_randomized_trials']} trials, 0 failures")

    with open(RESULTS / "polyglot_verification_report.json", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(report, indent=2) + "\n")
    print("\nALL 9 POLYGLOT ENGINES PASSED! Receipt saved to results/polyglot_verification_report.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
