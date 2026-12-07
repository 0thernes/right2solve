"""
Master Eight-Stack Polyglot Differential Oracle Runner.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0

Builds (if needed) and runs all 8 independent computational stacks and verifies
bit-for-bit differential agreement across every overlapping mathematical invariant:
  1. Safe Rust (`#![forbid(unsafe_code)]`)
  2. Zig 0.17.0 (`-O ReleaseFast`)
  3. ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror`) + Hand-written x86-64 NASM Assembly
  4. C++20 (`-std=c++20 -O3 -Wall -Wextra -Werror`, `__int128`)
  5. Eshkol (`v1.3.6-evolve` native JIT)
  6. Moonlab WASM (`moonlab.wasm` Grover amplitude amplification)
  7. QGTL (`qgtl-geometry.dll`) + Deterministic Seeded-RNG (`seeded-rng.dll`)
  8. Exact Python (`fractions.Fraction` + arbitrary-precision `int`)
"""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
ORACLES = ROOT / "oracles"
OUT_DIR = ROOT / "data" / "verification"
OUT_DIR.mkdir(parents=True, exist_ok=True)
ESHKOL_BIN = pathlib.Path(r"Z:\Tools\eshkol\current\bin\eshkol-run.exe")


def run_json(cmd: list[str], cwd: pathlib.Path) -> dict:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", check=True)
    return json.loads(proc.stdout)


def exact_python_reference() -> dict:
    # Exact r_3(N), r_4(N) for N = 1..12 via Python int bitmasks
    r3, r4, c3, c4 = [], [], [], []
    for n in range(1, 13):
        aps3 = [(1 << a) | (1 << (a + d)) | (1 << (a + 2 * d)) for a in range(n) for d in range(1, n) if a + 2 * d < n]
        aps4 = [(1 << a) | (1 << (a + d)) | (1 << (a + 2 * d)) | (1 << (a + 3 * d)) for a in range(n) for d in range(1, n) if a + 3 * d < n]
        b3 = b4 = cnt3 = cnt4 = 0
        for mask in range(1 << n):
            if not any((mask & am) == am for am in aps3):
                cnt3 += 1
                pc = mask.bit_count()
                if pc > b3:
                    b3 = pc
            if not any((mask & am) == am for am in aps4):
                cnt4 += 1
                pc = mask.bit_count()
                if pc > b4:
                    b4 = pc
        r3.append(b3)
        r4.append(b4)
        c3.append(cnt3)
        c4.append(cnt4)

    # Exact Fraction checks for harmonic thresholds
    f8 = sum(Fraction(1, p) for p in [3, 5, 7, 11, 13, 17, 19, 23])
    f26 = sum(
        Fraction(1, p)
        for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]
    )
    f35_m2 = sum(
        Fraction(1, p)
        for p in [
            3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167,
            173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317,
        ]
    )
    assert f8 == Fraction(111_429_982, 111_546_435)
    assert f26 < 1 and f35_m2 < 1

    # Exact Signed-Giuga M = 0 witness checks
    def signed_sum(ps, sg):
        n = 1
        for p in ps:
            n *= p
        return n, sum(s * (n // p) for p, s in zip(ps, sg)) - 1

    n3, d3 = signed_sum([3, 5, 7], [-1, 1, 1])
    n5, d5 = signed_sum([3, 5, 7, 103, 5407], [-1, 1, 1, -1, 1])
    assert n3 == 105 and d3 == 0
    assert n5 == 58_476_705 and d5 == 0

    return {
        "engine": "exact_python_fraction_int",
        "r3_1_to_12": r3,
        "r4_1_to_12": r4,
        "count3_1_to_12": c3,
        "count4_1_to_12": c4,
        "first8_odd_primes_sum_num": f8.numerator,
        "first8_odd_primes_sum_den": f8.denominator,
        "first26_ge5_sum_float": float(f26),
        "first35_mod3_eq2_sum_float": float(f35_m2),
        "n3_105_defect_num": d3,
        "n5_58476705_defect_num": d5,
    }


def main() -> None:
    rust_exe = ORACLES / "rust" / "target" / "release" / "lts_chebyshev_erdos_oracle.exe"
    if not rust_exe.exists():
        subprocess.run(["cargo", "build", "--release"], cwd=str(ORACLES / "rust"), check=True)
    c_exe = ORACLES / "c_asm" / "oracle_c11.exe"
    if not c_exe.exists():
        subprocess.run(["nasm", "-f", "win64", "cheb_ap_kernel.asm", "-o", "cheb_ap_kernel.obj"], cwd=str(ORACLES / "c_asm"), check=True)
        subprocess.run(["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "oracle_c11.c", "cheb_ap_kernel.obj", "-o", "oracle_c11.exe"], cwd=str(ORACLES / "c_asm"), check=True)
    cpp_exe = ORACLES / "cpp" / "oracle_cpp20.exe"
    if not cpp_exe.exists():
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "oracle_cpp20.cpp", "-o", "oracle_cpp20.exe"], cwd=str(ORACLES / "cpp"), check=True)
    zig_exe = ORACLES / "zig" / "oracle_zig.exe"
    if not zig_exe.exists():
        subprocess.run(["zig", "build-exe", "-O", "ReleaseFast", "-lc", "oracle_zig.zig"], cwd=str(ORACLES / "zig"), check=True)

    rust_res = run_json([str(rust_exe)], ORACLES / "rust")
    c_asm_res = run_json([str(c_exe)], ORACLES / "c_asm")
    cpp_res = run_json([str(cpp_exe)], ORACLES / "cpp")
    zig_res = run_json([str(zig_exe)], ORACLES / "zig")
    eshkol_res = run_json([str(ESHKOL_BIN), "-r", str(ORACLES / "eshkol" / "oracle_eshkol.esk")], ORACLES / "eshkol")
    moonlab_res = run_json(["node", str(ORACLES / "moonlab_qgtl_qrng" / "oracle_moonlab.cjs")], ORACLES / "moonlab_qgtl_qrng")
    qgtl_res = run_json([sys.executable, str(ORACLES / "moonlab_qgtl_qrng" / "oracle_qgtl_qrng.py")], ORACLES / "moonlab_qgtl_qrng")
    py_res = exact_python_reference()

    # Cross-language differential assertions (zero-tolerance exact equality!)
    assert rust_res["r3_1_to_15"] == c_asm_res["r3_1_to_15"] == zig_res["r3_1_to_15"]
    assert rust_res["r4_1_to_15"] == c_asm_res["r4_1_to_15"] == zig_res["r4_1_to_15"]
    assert rust_res["count3_1_to_15"] == c_asm_res["count3_1_to_15"] == zig_res["count3_1_to_15"]
    assert rust_res["count4_1_to_15"] == c_asm_res["count4_1_to_15"] == zig_res["count4_1_to_15"]
    assert rust_res["r3_1_to_15"][:12] == py_res["r3_1_to_12"]
    assert rust_res["r4_1_to_15"][:12] == py_res["r4_1_to_12"]
    assert rust_res["count3_1_to_15"][:12] == py_res["count3_1_to_12"]
    assert rust_res["count4_1_to_15"][:12] == py_res["count4_1_to_12"]

    assert rust_res["cheb_pairs_checked"] == c_asm_res["cheb_pairs_checked"] == zig_res["cheb_pairs_checked"] == 12317
    assert rust_res["cheb_mismatches"] == c_asm_res["cheb_mismatches"] == zig_res["cheb_mismatches"] == eshkol_res["cheb_mismatches"] == 0
    assert c_asm_res["asm_ap_mismatches"] == 0 and c_asm_res["cheb_asm_mismatches"] == 0

    assert rust_res["first8_odd_primes_sum_num"] == cpp_res["first8_odd_primes_sum_num"] == py_res["first8_odd_primes_sum_num"] == 111429982
    assert rust_res["first8_odd_primes_sum_den"] == cpp_res["first8_odd_primes_sum_den"] == py_res["first8_odd_primes_sum_den"] == 111546435
    assert rust_res["five_prime_signed_primary_count_p4_le_150"] == cpp_res["five_prime_signed_primary_count_p4_le_150"] == 15
    assert rust_res["five_prime_strong_mse2615963_count"] == cpp_res["five_prime_strong_mse2615963_count"] == 0
    assert rust_res["agoh_mod3_primes_le_10m_count"] == cpp_res["agoh_mod3_primes_le_10m_count"] == 332384
    assert rust_res["agoh_mod3_upper_scaled_1e15"] == cpp_res["agoh_mod3_upper_scaled_1e15"]

    assert eshkol_res["r3_3"] == rust_res["r3_1_to_15"][2] == 2
    assert eshkol_res["r4_3"] == rust_res["r4_1_to_15"][2] == 3
    assert eshkol_res["n3_105_signed_defect_num"] == py_res["n3_105_defect_num"] == 0
    assert eshkol_res["n5_58476705_signed_defect_num"] == py_res["n5_58476705_defect_num"] == 0

    # Cross-check Moonlab and QGTL r_k(N) values against Rust/C/Zig/Python!
    for item in moonlab_res["results"]:
        n, k, r_val = item["n"], item["k"], item["r_k_n"]
        expected = rust_res["r3_1_to_15"][n - 1] if k == 3 else rust_res["r4_1_to_15"][n - 1]
        assert r_val == expected, f"Moonlab r_{k}({n})={r_val} != {expected}"
    for m in qgtl_res["qgtl_manifolds"]:
        n, k, r_val = m["n"], m["k"], m["r_k_n"]
        expected = rust_res["r3_1_to_15"][n - 1] if k == 3 else rust_res["r4_1_to_15"][n - 1]
        assert r_val == expected, f"QGTL r_{k}({n})={r_val} != {expected}"

    summary = {
        "differential_agreement": "EXACT_ALL_8_STACKS",
        "stacks": {
            "1_safe_rust": rust_res,
            "2_zig": zig_res,
            "3_iso_c11_x86_64_nasm_asm": c_asm_res,
            "4_cpp20_int128": cpp_res,
            "5_eshkol_v1_3_6": eshkol_res,
            "6_moonlab_wasm": moonlab_res,
            "7_qgtl_and_seeded_rng": qgtl_res,
            "8_exact_python": py_res,
        },
    }
    (OUT_DIR / "polyglot_oracle_report.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("ALL 8 POLYGLOT ORACLES PASSED WITH EXACT DIFFERENTIAL AGREEMENT!")


if __name__ == "__main__":
    main()
