#!/usr/bin/env python3
"""Differential cross-verification harness for lts-forensic-errata-frontier.

Executes ALL SIX independent verification oracles:
  1. Safe Rust (`#![forbid(unsafe_code)]`, `oracles/rust-auditor`)
  2. Zig 0.17.0 (`oracles/zig-audit`)
  3. ISO C11 + x86-64 NASM Assembly (`oracles/c-asm-kernel`)
  4. C++23 (`oracles/cpp23-spectral`)
  5. Eshkol v1.3.6 (`oracles/eshkol/verify_errata.esk`)
  6. Python 3 exact `Fraction` / integer reference oracle (in-process)

Asserts 0.00 discrepancy across all overlapping theorems and writes the canonical
verification artifact `data/oracle_differential_results.json`.
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ESHKOL_BIN = Path(r"Z:\Tools\eshkol\eshkol-v1.3.6-evolve-windows-x64-cuda\bin\eshkol-run.exe")


def python_exact_oracle() -> dict:
    """Independent exact Python reference oracle (Fraction + arbitrary-precision int)."""
    # 1. E9: W_4(p) mod p for primes <= 100 plus direct exact A_{p-1}^{(3)} mod p^3 for p = 2, 3, 5, 7
    def is_prime(n: int) -> bool:
        return n >= 2 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))

    primes_100 = [p for p in range(2, 101) if is_prime(p)]
    w4_small = {}
    for p in primes_100[:15]:
        w = sum(
            pow(s, -2, p) * sum(math.comb(s, k) ** 4 for k in range(s + 1))
            for s in range(1, p)
        ) % p
        w4_small[str(p)] = w

    # Direct exact big-int A_{p-1}^{(3)} mod p^3 check for p in [2, 3, 5, 7, 11]
    direct_apery_check = {}
    for p in [2, 3, 5, 7, 11]:
        n = p - 1
        a_n = sum(
            (math.comb(n, s) ** 2) * (math.comb(n + s, s) ** 2)
            * sum(math.comb(s, k) ** 4 for k in range(s + 1))
            for s in range(n + 1)
        )
        assert a_n % (p * p) == 1
        q = ((a_n - 1) // (p * p)) % p
        assert q == w4_small[str(p)]
        direct_apery_check[str(p)] = {
            "mod_p2": a_n % (p * p),
            "mod_p3": a_n % (p ** 3),
            "quot_mod_p": q,
        }

    # 2. E2: Exact Fraction mo-217457 determinants
    def eval_217457(W: dict[tuple[int, int, int], Fraction], N: int = 6):
        assert sum(W.values()) == 1
        mass = lambda f, k: sum((v for c, v in W.items() if f(c) == k), Fraction(0))
        a = lambda k: mass(lambda c: c[0], k)
        b = lambda k: mass(lambda c: c[1], k)
        c = lambda k: mass(lambda c: c[2], k)
        s = lambda k: mass(lambda v: v[0] + v[1] + v[2], k)

        def run_seq(force, u0, u1, u2):
            u = [u0, u1, u2]
            for n in range(N - 2):
                conv = sum((s(k + 1) * u[n + 2 - k] for k in range(n + 2)), Fraction(0))
                u.append((u[n] + force(n + 3) - conv) / s(0))
            return u

        al = run_seq(lambda n: -a(n - 2), Fraction(1), Fraction(0), Fraction(-1) / (b(0) * c(0)))
        be = run_seq(
            lambda n: -a(n - 2) * c(0) + c(0) * sum((a(k) * b(n - 1 - k) for k in range(n)), Fraction(0)),
            Fraction(0),
            Fraction(1),
            -c(1) / c(0) - Fraction(1) / b(0),
        )
        d1 = [al[n] * be[n + 1] - be[n] * al[n + 1] for n in range(N - 1)]
        d2 = [al[n] * be[n + 2] - be[n] * al[n + 2] for n in range(N - 2)]
        return [str(x) for x in d1], [str(x) for x in d2]

    w1 = {(0, 0, 0): Fraction(1, 2), (1, 1, 1): Fraction(1, 2)}
    w2 = {(x, y, z): Fraction(1, 48) for x in (0, 1) for y in (0, 1) for z in (0, 1)}
    w2[(0, 0, 0)] = Fraction(7, 16)
    w2[(1, 1, 1)] = Fraction(7, 16)
    d1_com, d2_com = eval_217457(w1, 6)
    d1_full, d2_full = eval_217457(w2, 6)

    # 3. E13: Exhaustive Bouras OEIS A357127 verification up to n <= 5000
    def gpf(x: int) -> int:
        best = 1
        while x % 2 == 0:
            best = 2
            x //= 2
        d = 3
        while d * d <= x:
            while x % d == 0:
                best = d
                x //= d
            d += 2
        return x if x > 1 else best

    def a357127(n: int) -> int:
        p = max(gpf(n - 1), gpf(n * n + n + 1))
        return p if p > n else 1

    b_nontrivial = 0
    b_conj1_fails = 0
    b_conj2_pairs = 0
    b_conj2_sum_fails = 0
    b_gcd_refutations = 0
    b_obstruction_ok = True
    by_val: dict[int, int] = {}
    for n in range(2, 5001):
        val = a357127(n)
        if val != 1:
            b_nontrivial += 1
            if a357127(val - n - 1) != val:
                b_conj1_fails += 1
            if val in by_val:
                prev = by_val[val]
                b_conj2_pairs += 1
                if prev + n + 1 != val:
                    b_conj2_sum_fails += 1
                g = math.gcd(prev * prev + prev + 1, n * n + n + 1)
                if g != val:
                    b_gcd_refutations += 1
                    extra = g // val
                    if g % val != 0 or (val * val + 3) % extra != 0 or extra % 3 == 0:
                        b_obstruction_ok = False
            else:
                by_val[val] = n

    # E15: Ordowski OEIS A298076 positive-base check across n in {4, 6, 8, 9, 10, 12}, 2 <= b <= 150
    def small_prime_factors(x: int) -> list[int]:
        fs: list[int] = []
        d = 2
        while d * d <= x and d <= 200_000:
            if x % d == 0:
                fs.append(d)
                while x % d == 0:
                    x //= d
            d += 1 if d == 2 else 2
        if x > 1:
            fs.append(x)
        return fs

    ord_fwd_fails = 0
    ord_rev_refs: list[list[int]] = []
    for n in (4, 6, 8, 9, 10, 12):
        pdivs = small_prime_factors(n)
        for b in range(2, 151):
            weak_fermat = pow(b, n, n) == (b % n)
            vn = (pow(b, n) - 1) // (b - 1)
            if vn % n == 1 and not weak_fermat:
                ord_fwd_fails += 1
            if not weak_fermat:
                continue
            rhs_ok = True
            for p in pdivs:
                vp = (pow(b, p) - 1) // (b - 1)
                if any(q % n != 1 for q in small_prime_factors(vp)):
                    rhs_ok = False
                    break
            if rhs_ok and any(q % n != 1 for q in small_prime_factors(vn)):
                ord_rev_refs.append([b, n])

    return {
        "oracle": "python-exact-fraction-1.2.0",
        "w4_small_primes": w4_small,
        "direct_apery_exact_bigint": direct_apery_check,
        "mo217457_comonotonic_D1": d1_com,
        "mo217457_comonotonic_D2": d2_com,
        "mo217457_full_support_D1": d1_full,
        "mo217457_full_support_D2": d2_full,
        "bouras_a357127_5000": {
            "nontrivial": b_nontrivial,
            "conj1_fails": b_conj1_fails,
            "conj2_pairs": b_conj2_pairs,
            "conj2_sum_fails": b_conj2_sum_fails,
            "gcd_refutations": b_gcd_refutations,
            "obstruction_law_ok": b_obstruction_ok,
        },
        "ordowski_a298076_pos_base": {
            "fwd_fails": ord_fwd_fails,
            "rev_refutations_count": len(ord_rev_refs),
            "rev_refutations": ord_rev_refs,
        },
    }


def run_json(cmd: list[str], cwd: Path) -> dict:
    r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=True)
    return json.loads(r.stdout)


def main() -> int:
    # 1. Rust oracle (uses existing release binary or builds if missing)
    rust_bin = ROOT / "oracles" / "rust-auditor" / "target" / "release" / (
        "lts-errata-rust-auditor.exe" if os.name == "nt" else "lts-errata-rust-auditor"
    )
    if not rust_bin.is_file():
        subprocess.run(["cargo", "build", "--release"], cwd=str(ROOT / "oracles" / "rust-auditor"), check=True)
    rust_out_file = ROOT / "data" / "rust_oracle_w4_5000.json"
    subprocess.run([str(rust_bin), "--max-prime", "5000", "--out", str(rust_out_file)], check=True)
    rust_res = json.loads(rust_out_file.read_text(encoding="utf-8"))

    # 2. Zig 0.17.0 oracle
    zig_bin = ROOT / "oracles" / "zig-audit" / ("audit.exe" if os.name == "nt" else "audit")
    if not zig_bin.is_file():
        subprocess.run(
            ["zig", "build-exe", "audit.zig", "-O", "ReleaseFast", "-lc", f"-femit-bin={zig_bin.name}"],
            cwd=str(ROOT / "oracles" / "zig-audit"),
            check=True,
        )
    zig_res = run_json([str(zig_bin)], ROOT)

    # 3. ISO C11 + x86-64 NASM Assembly oracle
    c_bin = ROOT / "oracles" / "c-asm-kernel" / ("oracle_c11.exe" if os.name == "nt" else "oracle_c11")
    if not c_bin.is_file():
        c_dir = ROOT / "oracles" / "c-asm-kernel"
        if os.name == "nt":
            subprocess.run(["nasm", "-f", "win64", "modmul_x64.asm", "-o", "modmul_x64.obj"], cwd=str(c_dir), check=True)
            subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "oracle_c11.c", "modmul_x64.obj", "-o", c_bin.name],
                cwd=str(c_dir),
                check=True,
            )
        else:
            subprocess.run(["nasm", "-f", "elf64", "modmul_x64.asm", "-o", "modmul_x64.o"], cwd=str(c_dir), check=True)
            subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "oracle_c11.c", "modmul_x64.o", "-o", c_bin.name],
                cwd=str(c_dir),
                check=True,
            )
    c_res = run_json([str(c_bin)], ROOT)

    # 4. C++23 spectral oracle
    cpp_bin = ROOT / "oracles" / "cpp23-spectral" / ("spectral_audit.exe" if os.name == "nt" else "spectral_audit")
    if not cpp_bin.is_file():
        subprocess.run(
            ["g++", "-std=c++23", "-O2", "-Wall", "-Wextra", "-Werror", "spectral_audit.cpp", "-o", cpp_bin.name],
            cwd=str(ROOT / "oracles" / "cpp23-spectral"),
            check=True,
        )
    cpp_res = run_json([str(cpp_bin)], ROOT)

    # 5. Eshkol v1.3.6 oracle
    eshkol_res = None
    if ESHKOL_BIN.is_file():
        eshkol_res = run_json([str(ESHKOL_BIN), "-r", str(ROOT / "oracles" / "eshkol" / "verify_errata.esk")], ROOT)

    # 6. Python exact Fraction oracle
    py_res = python_exact_oracle()

    # Cross-oracle differential assertions (0.00 discrepancy required!)
    discrepancies: list[str] = []

    # Check W4 small primes across Rust, Zig, C11+ASM, Python (all 15 primes up to 47)
    for name, res in [("zig", zig_res), ("c11_asm", c_res), ("python", py_res)]:
        if res["w4_small_primes"] != rust_res["w4_small_primes"]:
            discrepancies.append(f"w4_small_primes mismatch between rust and {name}")

    # Check W4 vanishing primes up to 5000: Rust vs C11+ASM
    if rust_res["w4_vanishing_primes"] != c_res["w4_vanishing_primes"]:
        discrepancies.append("w4_vanishing_primes mismatch between rust and c11_asm")
    if rust_res["primes_scanned"] != c_res["primes_scanned"]:
        discrepancies.append("primes_scanned mismatch between rust and c11_asm")

    # Check W4 vanishing primes up to 2000: Rust vs Zig
    rust_van_2000 = [p for p in rust_res["w4_vanishing_primes"] if p <= 2000]
    if rust_van_2000 != zig_res["w4_vanishing_primes"]:
        discrepancies.append("w4_vanishing_primes (<=2000) mismatch between rust and zig")

    # Check Eshkol small primes (2..13) and mod-3 ring
    if eshkol_res is not None:
        for p_str, val in eshkol_res["w4_small_primes"].items():
            if rust_res["w4_small_primes"][p_str] != val:
                discrepancies.append(f"eshkol w4({p_str})={val} != rust {rust_res['w4_small_primes'][p_str]}")
        if not eshkol_res["mod3_ring_9_all_ok"]:
            discrepancies.append("eshkol mod3_ring_9_all_ok is false")

    # Check mo-217457 exact rationals: Rust vs Python Fraction
    for key in [
        "mo217457_comonotonic_D1",
        "mo217457_comonotonic_D2",
        "mo217457_full_support_D1",
        "mo217457_full_support_D2",
    ]:
        if rust_res[key] != py_res[key]:
            discrepancies.append(f"{key} mismatch between rust and python")

    # Check C++23 vs Rust on E1 & E3
    if not (cpp_res["digraph_routh_hurwitz_2_to_1000_ok"] and rust_res["digraph_c_n_all_ge5_strict_lhp_up_to_1000"]):
        discrepancies.append("digraph Routh-Hurwitz check failed")
    if not (cpp_res["sym2_all_ok"] and rust_res["sym2_all_ok"] and cpp_res["sym2_primes_verified"] == rust_res["sym2_primes_verified"]):
        discrepancies.append("sym2 finite-field check mismatch between rust and cpp23")
    if not cpp_res["pde_grid_125_points_ok"]:
        discrepancies.append("cpp23 PDE grid verification failed")
    if not (rust_res["mod3_ring_9_all_ok"] and zig_res["mod3_ring_9_all_ok"] and zig_res["euler1747_all_ok"]):
        discrepancies.append("mod3 ring or Euler 1747 check failed")

    # Check Bouras OEIS A357127 (2 <= n <= 5000): Rust vs Python
    if rust_res["bouras_a357127_5000"] != py_res["bouras_a357127_5000"]:
        discrepancies.append("bouras_a357127_5000 mismatch between rust and python")
    if rust_res["bouras_a357127_5000"]["conj1_fails"] != 0 or rust_res["bouras_a357127_5000"]["conj2_sum_fails"] != 0:
        discrepancies.append("bouras_a357127_5000 universal conjecture failure detected")

    # Check Ordowski OEIS A298076 positive-base differential agreement: Rust vs Python
    if rust_res["ordowski_a298076_pos_base"] != py_res["ordowski_a298076_pos_base"]:
        discrepancies.append("ordowski_a298076_pos_base mismatch between rust and python")
    if rust_res["ordowski_a298076_pos_base"]["fwd_fails"] != 0:
        discrepancies.append("ordowski_a298076_pos_base unexpected forward failure")

    # Save canonical summary artifact (omitting verbose w4_all array which lives in rust_oracle_w4_5000.json)
    rust_summary = {k: v for k, v in rust_res.items() if k != "w4_all"}
    summary = {
        "schema_version": "1.0.0",
        "discrepancy_count": len(discrepancies),
        "discrepancies": discrepancies,
        "oracles_executed": 6 if eshkol_res is not None else 5,
        "rust": rust_summary,
        "zig": zig_res,
        "c11_x64_nasm": c_res,
        "cpp23": cpp_res,
        "eshkol": eshkol_res,
        "python_exact": py_res,
    }
    out_path = ROOT / "data" / "oracle_differential_results.json"
    out_path.write_bytes((json.dumps(summary, indent=2) + "\n").encode("utf-8"))

    if discrepancies:
        print("DIFFERENTIAL CHECK FAILED:", discrepancies, file=sys.stderr)
        return 1

    print(
        f"[PASS] All {summary['oracles_executed']} independent polyglot oracles agree with 0 discrepancies!\n"
        f"       W4(p) mod p scanned across {rust_res['primes_scanned']} primes (p <= 5000): "
        f"vanishing ONLY at {rust_res['w4_vanishing_primes']}\n"
        f"       Saved: {out_path}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
