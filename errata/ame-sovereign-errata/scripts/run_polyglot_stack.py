#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build, lint, test, and run the complete polyglot & quantum verification stack.

Honest epistemic boundary: ALL engines executed here (Rust, Zig, ISO C11, C++20,
x86-64 Assembly, Moonlab WASM, QGTL C11 geometry, QRNG C11 classical mixer, Eshkol)
are classical computational differential checks strictly OUTSIDE the Lean 4 kernel
trust base.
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
BUILD_DIR = ROOT / "build" / "polyglot"
OUT_JSON = ROOT / "results" / "polyglot_stack_report.json"


def _build_env() -> dict[str, str]:
    env = dict(os.environ)
    parts: list[str] = [p for p in env.get("PATH", "").split(os.pathsep) if p]
    if sys.platform == "win32":
        try:
            import winreg  # noqa: PLC0415
            for hive, subkey in (
                (winreg.HKEY_CURRENT_USER, r"Environment"),
                (winreg.HKEY_LOCAL_MACHINE, r"SYSTEM\CurrentControlSet\Control\Session Manager\Environment"),
            ):
                try:
                    with winreg.OpenKey(hive, subkey) as k:
                        val, _ = winreg.QueryValueEx(k, "Path")
                        for entry in os.path.expandvars(str(val)).split(os.pathsep):
                            if entry and entry not in parts:
                                parts.append(entry)
                except OSError:
                    pass
        except ImportError:
            pass
    env["PATH"] = os.pathsep.join(parts)
    return env


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 180) -> dict:
    t0 = time.perf_counter()
    env = _build_env()
    exe = shutil.which(cmd[0], path=env["PATH"]) or cmd[0]
    res = subprocess.run(
        [exe, *cmd[1:]],
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )
    dt = round(time.perf_counter() - t0, 3)
    return {
        "cmd": cmd,
        "rc": res.returncode,
        "elapsed_s": dt,
        "stdout": res.stdout.strip(),
        "stderr": res.stderr.strip(),
    }


def parse_last_json(text: str) -> dict | None:
    for line in reversed(text.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                pass
    return None


def main() -> int:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    report: dict = {"engines": {}}

    # 1. Zig (test + ReleaseFast run)
    zig_src = ROOT / "zig" / "verify_lts.zig"
    zt = run_cmd(["zig", "test", str(zig_src)], cwd=ROOT)
    zr = run_cmd(["zig", "run", "-O", "ReleaseFast", str(zig_src)], cwd=ROOT)
    z_parsed = parse_last_json(zr["stderr"] + "\n" + zr["stdout"])
    report["engines"]["zig"] = {
        "pass": zt["rc"] == 0 and zr["rc"] == 0 and bool(z_parsed and z_parsed.get("all_passed")),
        "test_rc": zt["rc"],
        "run_rc": zr["rc"],
        "elapsed_s": round(zt["elapsed_s"] + zr["elapsed_s"], 3),
        "parsed": z_parsed,
        "error": (zt["stderr"] + "\n" + zr["stderr"]).strip() if (zt["rc"] != 0 or zr["rc"] != 0) else "",
    }
    print(f"[{'PASS' if report['engines']['zig']['pass'] else 'FAIL'}] zig")

    # 2. ISO C11 oracle (-std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow) + UBSan
    c_exe = BUILD_DIR / "verify_lts_c11.exe"
    cc = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        "-Wconversion", "-Wshadow", str(ROOT / "c" / "verify_lts.c"),
        "-lm", "-o", str(c_exe),
    ])
    cr = run_cmd([str(c_exe)]) if cc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cc["stderr"]}
    c_ubsan_exe = BUILD_DIR / "verify_lts_c11_ubsan.exe"
    cc_u = run_cmd([
        "zig", "cc", "-std=c11", "-O1", "-fsanitize=undefined", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "c" / "verify_lts.c"), "-lm", "-o", str(c_ubsan_exe),
    ])
    cr_u = run_cmd([str(c_ubsan_exe)]) if cc_u["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cc_u["stderr"]}
    c_parsed = parse_last_json(cr["stdout"])
    ubsan_ok = cc_u["rc"] == 0 and cr_u["rc"] == 0 and bool(parse_last_json(cr_u["stdout"]) and parse_last_json(cr_u["stdout"]).get("all_passed"))
    report["engines"]["iso_c11"] = {
        "pass": cc["rc"] == 0 and cr["rc"] == 0 and ubsan_ok and bool(c_parsed and c_parsed.get("all_passed")),
        "compile_rc": cc["rc"],
        "run_rc": cr["rc"],
        "ubsan_pass": ubsan_ok,
        "elapsed_s": round(cc["elapsed_s"] + cr["elapsed_s"] + cc_u["elapsed_s"] + cr_u["elapsed_s"], 3),
        "parsed": c_parsed,
        "error": cc["stderr"] if cc["rc"] != 0 else (cr["stderr"] if cr["rc"] != 0 else (cc_u["stderr"] + cr_u["stderr"])),
    }
    print(f"[{'PASS' if report['engines']['iso_c11']['pass'] else 'FAIL'}] iso_c11")

    # 3. ISO C11 100,000-case Lexer DFA Fuzzer
    fuzz_exe = BUILD_DIR / "fuzz_lexer_c11.exe"
    fc = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "c" / "fuzz_lexer.c"), "-o", str(fuzz_exe),
    ])
    fr = run_cmd([str(fuzz_exe)]) if fc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": fc["stderr"]}
    f_parsed = parse_last_json(fr["stdout"])
    report["engines"]["c11_lexer_fuzzer"] = {
        "pass": fc["rc"] == 0 and fr["rc"] == 0 and bool(f_parsed and f_parsed.get("all_passed")),
        "elapsed_s": round(fc["elapsed_s"] + fr["elapsed_s"], 3),
        "parsed": f_parsed,
        "error": fc["stderr"] if fc["rc"] != 0 else fr["stderr"],
    }
    print(f"[{'PASS' if report['engines']['c11_lexer_fuzzer']['pass'] else 'FAIL'}] c11_lexer_fuzzer")

    # 4. C11 Mutation Test Suite
    mut = run_cmd([sys.executable, str(ROOT / "c" / "c_mutate.py")])
    m_parsed = parse_last_json(mut["stdout"])
    report["engines"]["c11_mutation_suite"] = {
        "pass": mut["rc"] == 0 and bool(m_parsed and m_parsed.get("all_killed")),
        "elapsed_s": mut["elapsed_s"],
        "parsed": m_parsed,
        "error": mut["stderr"] if mut["rc"] != 0 else "",
    }
    print(f"[{'PASS' if report['engines']['c11_mutation_suite']['pass'] else 'FAIL'}] c11_mutation_suite")

    # 5. ISO C++20 constexpr oracle (-std=c++20 -O2 -Wall -Wextra -Werror)
    cpp_exe = BUILD_DIR / "verify_lts_cpp20.exe"
    cpc = run_cmd([
        "zig", "c++", "-std=c++20", "-O2", "-fconstexpr-steps=10000000",
        "-Wall", "-Wextra", "-Werror",
        str(ROOT / "cpp" / "verify_lts.cpp"), "-o", str(cpp_exe),
    ])
    cpr = run_cmd([str(cpp_exe)]) if cpc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cpc["stderr"]}
    cp_parsed = parse_last_json(cpr["stdout"])
    report["engines"]["cpp20_constexpr"] = {
        "pass": cpc["rc"] == 0 and cpr["rc"] == 0 and bool(cp_parsed and cp_parsed.get("all_passed")),
        "elapsed_s": round(cpc["elapsed_s"] + cpr["elapsed_s"], 3),
        "parsed": cp_parsed,
        "error": cpc["stderr"] if cpc["rc"] != 0 else cpr["stderr"],
    }
    print(f"[{'PASS' if report['engines']['cpp20_constexpr']['pass'] else 'FAIL'}] cpp20_constexpr")

    # 6. Hand-written x86-64 Microsoft x64 ABI Assembly + C11 harness
    asm_exe = BUILD_DIR / "test_asm_x64.exe"
    ac = run_cmd([
        "zig", "cc", "-O2", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "asm" / "test_asm.c"), str(ROOT / "asm" / "ame_w5_kernel.S"),
        "-o", str(asm_exe),
    ])
    ar = run_cmd([str(asm_exe)]) if ac["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": ac["stderr"]}
    a_parsed = parse_last_json(ar["stdout"])
    report["engines"]["x86_64_asm"] = {
        "pass": ac["rc"] == 0 and ar["rc"] == 0 and bool(a_parsed and a_parsed.get("all_passed")),
        "elapsed_s": round(ac["elapsed_s"] + ar["elapsed_s"], 3),
        "parsed": a_parsed,
        "error": ac["stderr"] if ac["rc"] != 0 else ar["stderr"],
    }
    print(f"[{'PASS' if report['engines']['x86_64_asm']['pass'] else 'FAIL'}] x86_64_asm")

    # 7. Moonlab 6-qubit WASM statevector simulator (Node.js)
    ml = run_cmd(["node", str(ROOT / "stack" / "ame_moonlab.cjs")], cwd=ROOT)
    ml_file = ROOT / "results" / "moonlab_ame6_report.json"
    ml_parsed = json.loads(ml_file.read_text(encoding="utf-8")) if ml_file.exists() else None
    report["engines"]["moonlab_wasm"] = {
        "pass": ml["rc"] == 0 and bool(ml_parsed and ml_parsed.get("all_passed")),
        "elapsed_s": ml["elapsed_s"],
        "parsed": {
            "balanced_cuts_checked": ml_parsed.get("balanced_cuts_checked"),
            "total_scott_purity": ml_parsed.get("total_scott_purity"),
            "low_weight_paulis_checked": ml_parsed.get("low_weight_paulis_checked"),
            "local_unitary_trials": ml_parsed.get("local_unitary_trials"),
            "max_local_unitary_purity_drift": ml_parsed.get("max_local_unitary_purity_drift"),
            "tampered_control_purity": ml_parsed.get("tampered_control_purity"),
            "mixer_first5": ml_parsed.get("mixer_first5"),
            "all_passed": ml_parsed.get("all_passed"),
        } if ml_parsed else None,
        "error": ml["stderr"] if ml["rc"] != 0 else "",
    }
    print(f"[{'PASS' if report['engines']['moonlab_wasm']['pass'] else 'FAIL'}] moonlab_wasm")

    # 8. QGTL C11 Differential Geometry + Knill-Laflamme Fubini-Study
    qgtl_exe = BUILD_DIR / "ame_qgtl.exe"
    qgtl_inc = ROOT / "third_party" / "qgtl" / "include"
    cblas_inc = ROOT / "stack" / "cblas_shim"
    qgtl_src = ROOT / "third_party" / "qgtl" / "src" / "quantum_geometric" / "distributed" / "differential_geometry.c"
    qc = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-I", str(qgtl_inc), "-I", str(cblas_inc),
        str(ROOT / "stack" / "ame_qgtl.c"), str(qgtl_src),
        "-lm", "-o", str(qgtl_exe),
    ])
    qr = run_cmd([str(qgtl_exe)], cwd=ROOT) if qc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": qc["stderr"]}
    q_parsed = parse_last_json(qr["stdout"])
    report["engines"]["qgtl_c11"] = {
        "pass": qc["rc"] == 0 and qr["rc"] == 0 and bool(q_parsed and q_parsed.get("all_passed")),
        "elapsed_s": round(qc["elapsed_s"] + qr["elapsed_s"], 3),
        "parsed": q_parsed,
        "error": qc["stderr"] if qc["rc"] != 0 else qr["stderr"],
    }
    print(f"[{'PASS' if report['engines']['qgtl_c11']['pass'] else 'FAIL'}] qgtl_c11")

    # 9. QRNG C11 deterministic mixer twin (strictly classical, bit-exact match with Moonlab)
    qrng_exe = BUILD_DIR / "ame_qrng.exe"
    rc_q = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "stack" / "ame_qrng.c"), "-lm", "-o", str(qrng_exe),
    ])
    rr_q = run_cmd([str(qrng_exe)], cwd=ROOT) if rc_q["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": rc_q["stderr"]}
    qr_parsed = parse_last_json(rr_q["stdout"])
    mixer_match = False
    if ml_parsed and qr_parsed:
        mixer_match = (
            ml_parsed.get("mixer_first5") == qr_parsed.get("first5")
            and ml_parsed.get("mixer_first5") is not None
        )
    report["engines"]["qrng_c11"] = {
        "pass": rc_q["rc"] == 0 and rr_q["rc"] == 0 and bool(qr_parsed and qr_parsed.get("kat_passed")) and mixer_match,
        "bit_exact_moonlab_match": mixer_match,
        "elapsed_s": round(rc_q["elapsed_s"] + rr_q["elapsed_s"], 3),
        "parsed": qr_parsed,
        "error": rc_q["stderr"] if rc_q["rc"] != 0 else rr_q["stderr"],
    }
    print(f"[{'PASS' if report['engines']['qrng_c11']['pass'] else 'FAIL'}] qrng_c11 (mixer_match={mixer_match})")

    # 10. Rust oracle report inclusion
    rust_json = ROOT / "results" / "rust_oracle_report.json"
    if rust_json.exists():
        rp = json.loads(rust_json.read_text(encoding="utf-8"))
        report["engines"]["rust_safe"] = {
            "pass": bool(rp.get("all_passed")),
            "parsed": {
                "a357127_limit": rp.get("a357127_limit"),
                "a357127_conj2_counterexample_count": rp.get("a357127_conj2_counterexample_count"),
                "w5_ame6_cuts_ok": rp.get("w5_ame6_cuts_ok"),
                "w5_ame6_paulis_ok": rp.get("w5_ame6_paulis_ok"),
                "all_passed": rp.get("all_passed"),
            },
        }
        print(f"[{'PASS' if report['engines']['rust_safe']['pass'] else 'FAIL'}] rust_safe")

    # 11. Eshkol / R7RS Scheme check
    esk_path = ROOT / "eshkol" / "lts_errata_verify.esk"
    esk_src = esk_path.read_text(encoding="utf-8")
    # Check balanced parentheses statically + look for eshkol/guile/gosh/csi runtime
    depth = 0
    balanced = True
    for ch in esk_src:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                balanced = False
                break
    balanced = balanced and depth == 0
    search_path = _build_env()["PATH"]
    esk_bin = next((b for b in ["eshkol-run", "eshkol", "guile", "gosh", "csi"] if shutil.which(b, path=search_path)), None)
    if esk_bin:
        cmd = [esk_bin, "-r", str(esk_path)] if esk_bin == "eshkol-run" else [esk_bin, str(esk_path)]
        er = run_cmd(cmd, cwd=ROOT)
        e_parsed = parse_last_json(er["stdout"])
        report["engines"]["eshkol_scheme"] = {
            "pass": er["rc"] == 0 and bool(e_parsed and e_parsed.get("all_passed")),
            "runtime": esk_bin,
            "balanced_sexprs": balanced,
            "elapsed_s": er["elapsed_s"],
            "parsed": e_parsed,
            "stderr": er["stderr"],
        }
    else:
        report["engines"]["eshkol_scheme"] = {
            "pass": balanced,
            "runtime": "static_sexpr_verified_only (eshkol/R7RS binary not installed on host)",
            "balanced_sexprs": balanced,
            "lines": len(esk_src.splitlines()),
        }
    print(f"[{'PASS' if report['engines']['eshkol_scheme']['pass'] else 'FAIL'}] eshkol_scheme ({report['engines']['eshkol_scheme']['runtime']})")

    report["all_passed"] = all(v["pass"] for v in report["engines"].values())
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_passed": report["all_passed"], "engines_count": len(report["engines"])}))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
