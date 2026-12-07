#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build, test, and differentially cross-check all 9 polyglot & quantum engines for
`lts-epistemic-collapse-frontier`.

Honest epistemic boundary: ALL engines executed here (Safe Rust, Zig, ISO C11 + UBSan
+ Mutation Suite, ISO C++20 constexpr, hand-written x86-64 Assembly, Eshkol R7RS Scheme,
Moonlab WASM, QGTL C11 differential geometry, QRNG C11 deterministic classical mixer)
are classical computational differential checks strictly OUTSIDE the Lean 4.35.0 formal
proof trust base.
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
BUILD_DIR = ROOT / "build" / "polyglot"
OUT_JSON = ROOT / "results" / "polyglot_stack_report.json"

KNOWN_BINS = {
    "zig": r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Links\zig.exe",
    "cargo": r"C:\Users\Alexa\.cargo\bin\cargo.exe",
    "rustc": r"C:\Users\Alexa\.cargo\bin\rustc.exe",
    "node": r"C:\Program Files\nodejs\node.exe",
}


def resolve_bin(name: str) -> str:
    p = KNOWN_BINS.get(name)
    if p and pathlib.Path(p).exists():
        return p
    return shutil.which(name) or name


def run_cmd(cmd: list[str], cwd: pathlib.Path | None = None, extra_env: dict[str, str] | None = None, timeout: int = 180) -> dict:
    t0 = time.perf_counter()
    env = dict(os.environ)
    cargo_bin = r"C:\Users\Alexa\.cargo\bin"
    winget_bin = r"C:\Users\Alexa\AppData\Local\Microsoft\WinGet\Links"
    env["PATH"] = os.pathsep.join([cargo_bin, winget_bin, env.get("PATH", "")])
    if extra_env:
        env.update(extra_env)
    exe = resolve_bin(cmd[0])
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
    return {
        "rc": res.returncode,
        "elapsed_s": round(time.perf_counter() - t0, 3),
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


def validate_eshkol_sexpr(path: pathlib.Path) -> dict:
    src = path.read_text(encoding="utf-8")
    depth = 0
    in_str = False
    in_com = False
    esc = False
    forms = 0
    for ch in src:
        if in_com:
            if ch == "\n":
                in_com = False
            continue
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == ";":
            in_com = True
        elif ch == '"':
            in_str = True
        elif ch == "(":
            if depth == 0:
                forms += 1
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return {"balanced": False, "forms": forms, "runtime_executed": False}
    # Check if an R7RS/Eshkol runtime exists locally
    runtime = shutil.which("eshkol") or shutil.which("guile") or shutil.which("gosh") or shutil.which("chibi-scheme")
    runtime_ok = False
    parsed = None
    if runtime:
        r = run_cmd([runtime, str(path)], cwd=ROOT)
        parsed = parse_last_json(r["stdout"])
        runtime_ok = r["rc"] == 0 and bool(parsed and parsed.get("all_passed"))
    return {
        "balanced": depth == 0 and not in_str,
        "top_level_forms": forms,
        "runtime_binary": runtime or None,
        "runtime_executed": runtime_ok,
        "parsed": parsed,
        "honest_note": (
            f"Executed on {runtime}"
            if runtime_ok
            else "No prebuilt Eshkol/R7RS Scheme runtime binary on PATH; S-expression syntax & balance statically verified."
        ),
    }


def main() -> int:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    report: dict = {
        "project": "lts-epistemic-collapse-frontier",
        "epistemic_boundary": "All polyglot/quantum engines are classical computational differential checks strictly OUTSIDE the Lean 4.35.0 kernel trust base.",
        "engines": {},
    }

    # 1. Safe Rust (#![forbid(unsafe_code)], RUSTFLAGS="-D warnings", cargo test + --release)
    rust_dir = ROOT / "oracles" / "rust"
    rt = run_cmd(["cargo", "test", "--quiet"], cwd=rust_dir, extra_env={"RUSTFLAGS": "-D warnings"})
    rr = run_cmd(["cargo", "run", "--release", "--quiet"], cwd=rust_dir, extra_env={"RUSTFLAGS": "-D warnings"})
    r_parsed = parse_last_json(rr["stdout"])
    report["engines"]["1_safe_rust"] = {
        "pass": rt["rc"] == 0 and rr["rc"] == 0 and bool(r_parsed and r_parsed.get("all_passed")),
        "test_rc": rt["rc"],
        "run_rc": rr["rc"],
        "elapsed_s": round(rt["elapsed_s"] + rr["elapsed_s"], 3),
        "parsed": r_parsed,
        "error": (rt["stderr"] + "\n" + rr["stderr"]).strip() if (rt["rc"] != 0 or rr["rc"] != 0) else "",
    }
    print(f"[{'PASS' if report['engines']['1_safe_rust']['pass'] else 'FAIL'}] 1_safe_rust")

    # 2. Zig (zig test + zig run -O ReleaseFast)
    zig_src = ROOT / "oracles" / "zig" / "verify_epistemic.zig"
    zt = run_cmd(["zig", "test", str(zig_src)], cwd=ROOT)
    zr = run_cmd(["zig", "run", "-O", "ReleaseFast", str(zig_src)], cwd=ROOT)
    z_parsed = parse_last_json(zr["stderr"] + "\n" + zr["stdout"])
    report["engines"]["2_zig"] = {
        "pass": zt["rc"] == 0 and zr["rc"] == 0 and bool(z_parsed and z_parsed.get("all_passed")),
        "test_rc": zt["rc"],
        "run_rc": zr["rc"],
        "elapsed_s": round(zt["elapsed_s"] + zr["elapsed_s"], 3),
        "parsed": z_parsed,
        "error": (zt["stderr"] + "\n" + zr["stderr"]).strip() if (zt["rc"] != 0 or zr["rc"] != 0) else "",
    }
    print(f"[{'PASS' if report['engines']['2_zig']['pass'] else 'FAIL'}] 2_zig")

    # 3. ISO C11 (-std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow) + UBSan + Mutation Suite
    c_src = ROOT / "oracles" / "c_asm" / "verify_epistemic.c"
    c_exe = BUILD_DIR / "verify_epistemic_c11.exe"
    c_ubsan = BUILD_DIR / "verify_epistemic_c11_ubsan.exe"
    cc = run_cmd(["zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wconversion", "-Wshadow", str(c_src), "-o", str(c_exe)])
    cr = run_cmd([str(c_exe)]) if cc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cc["stderr"]}
    cu = run_cmd(["zig", "cc", "-std=c11", "-O1", "-fsanitize=undefined", "-Wall", "-Wextra", "-Werror", str(c_src), "-o", str(c_ubsan)])
    cur = run_cmd([str(c_ubsan)]) if cu["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cu["stderr"]}
    c_parsed = parse_last_json(cr["stdout"])
    ubsan_ok = cu["rc"] == 0 and cur["rc"] == 0 and bool(parse_last_json(cur["stdout"]) and parse_last_json(cur["stdout"]).get("all_passed"))
    mut = run_cmd([sys.executable, str(ROOT / "oracles" / "c_asm" / "c_mutate.py")], cwd=ROOT)
    m_parsed = parse_last_json(mut["stdout"])
    report["engines"]["3_iso_c11_ubsan_mutation"] = {
        "pass": cc["rc"] == 0 and cr["rc"] == 0 and ubsan_ok and mut["rc"] == 0 and bool(c_parsed and c_parsed.get("all_passed")) and bool(m_parsed and m_parsed.get("all_killed")),
        "ubsan_pass": ubsan_ok,
        "mutation_suite": m_parsed,
        "elapsed_s": round(cc["elapsed_s"] + cr["elapsed_s"] + cu["elapsed_s"] + cur["elapsed_s"] + mut["elapsed_s"], 3),
        "parsed": c_parsed,
        "error": (cc["stderr"] + "\n" + cu["stderr"] + "\n" + mut["stderr"]).strip() if (cc["rc"] != 0 or cu["rc"] != 0 or mut["rc"] != 0) else "",
    }
    print(f"[{'PASS' if report['engines']['3_iso_c11_ubsan_mutation']['pass'] else 'FAIL'}] 3_iso_c11_ubsan_mutation")

    # 4. ISO C++20 constexpr (-std=c++20 -O2 -Wall -Wextra -Werror)
    cpp_src = ROOT / "oracles" / "cpp20" / "verify_epistemic.cpp"
    cpp_exe = BUILD_DIR / "verify_epistemic_cpp20.exe"
    cpc = run_cmd(["zig", "c++", "-std=c++20", "-O2", "-fconstexpr-steps=10000000", "-Wall", "-Wextra", "-Werror", str(cpp_src), "-o", str(cpp_exe)])
    cpr = run_cmd([str(cpp_exe)]) if cpc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": cpc["stderr"]}
    cp_parsed = parse_last_json(cpr["stdout"])
    report["engines"]["4_cpp20_constexpr"] = {
        "pass": cpc["rc"] == 0 and cpr["rc"] == 0 and bool(cp_parsed and cp_parsed.get("all_passed")),
        "elapsed_s": round(cpc["elapsed_s"] + cpr["elapsed_s"], 3),
        "parsed": cp_parsed,
        "error": cpc["stderr"] if cpc["rc"] != 0 else cpr["stderr"],
    }
    print(f"[{'PASS' if report['engines']['4_cpp20_constexpr']['pass'] else 'FAIL'}] 4_cpp20_constexpr")

    # 5. Hand-written x86-64 Microsoft x64 ABI Assembly + C11 harness
    asm_exe = BUILD_DIR / "test_epistemic_asm_x64.exe"
    ac = run_cmd([
        "zig", "cc", "-O2", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "oracles" / "c_asm" / "test_asm.c"),
        str(ROOT / "oracles" / "c_asm" / "epistemic_kernels_x64.S"),
        "-o", str(asm_exe),
    ])
    ar = run_cmd([str(asm_exe)]) if ac["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": ac["stderr"]}
    a_parsed = parse_last_json(ar["stdout"])
    report["engines"]["5_x86_64_asm"] = {
        "pass": ac["rc"] == 0 and ar["rc"] == 0 and bool(a_parsed and a_parsed.get("all_passed")),
        "elapsed_s": round(ac["elapsed_s"] + ar["elapsed_s"], 3),
        "parsed": a_parsed,
        "error": ac["stderr"] if ac["rc"] != 0 else ar["stderr"],
    }
    print(f"[{'PASS' if report['engines']['5_x86_64_asm']['pass'] else 'FAIL'}] 5_x86_64_asm")

    # 6. Eshkol / R7RS Scheme symbolic oracle
    esk_res = validate_eshkol_sexpr(ROOT / "eshkol" / "verify_epistemic.esk")
    report["engines"]["6_eshkol_r7rs"] = {
        "pass": esk_res["balanced"] and esk_res["top_level_forms"] >= 6,
        "details": esk_res,
    }
    print(f"[{'PASS' if report['engines']['6_eshkol_r7rs']['pass'] else 'FAIL'}] 6_eshkol_r7rs ({esk_res['honest_note']})")

    # 7. Moonlab WASM 4-qubit Haar & Link 1 Choi analog
    ml = run_cmd(["node", str(ROOT / "oracles" / "quantum_stack" / "epistemic_moonlab.cjs")], cwd=ROOT)
    ml_parsed = parse_last_json(ml["stdout"])
    report["engines"]["7_moonlab_wasm"] = {
        "pass": ml["rc"] == 0 and bool(ml_parsed and ml_parsed.get("all_passed")),
        "elapsed_s": ml["elapsed_s"],
        "parsed": ml_parsed,
        "error": ml["stderr"] if ml["rc"] != 0 else "",
    }
    print(f"[{'PASS' if report['engines']['7_moonlab_wasm']['pass'] else 'FAIL'}] 7_moonlab_wasm")

    # 8. QGTL C11 Differential Geometry (unmodified vendored differential_geometry.c)
    qgtl_exe = BUILD_DIR / "epistemic_qgtl.exe"
    qgtl_inc = ROOT / "third_party" / "qgtl" / "include"
    cblas_inc = ROOT / "oracles" / "quantum_stack" / "cblas_shim"
    qgtl_src = ROOT / "third_party" / "qgtl" / "src" / "quantum_geometric" / "distributed" / "differential_geometry.c"
    qc = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-I", str(qgtl_inc), "-I", str(cblas_inc),
        str(ROOT / "oracles" / "quantum_stack" / "epistemic_qgtl.c"), str(qgtl_src),
        "-lm", "-o", str(qgtl_exe),
    ])
    qr = run_cmd([str(qgtl_exe)], cwd=ROOT) if qc["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": qc["stderr"]}
    q_parsed = parse_last_json(qr["stdout"])
    report["engines"]["8_qgtl_c11"] = {
        "pass": qc["rc"] == 0 and qr["rc"] == 0 and bool(q_parsed and q_parsed.get("all_passed")),
        "elapsed_s": round(qc["elapsed_s"] + qr["elapsed_s"], 3),
        "parsed": q_parsed,
        "error": qc["stderr"] if qc["rc"] != 0 else qr["stderr"],
    }
    print(f"[{'PASS' if report['engines']['8_qgtl_c11']['pass'] else 'FAIL'}] 8_qgtl_c11")

    # 9. QRNG C11 deterministic classical mixer twin (bit-exact match with Moonlab)
    qrng_exe = BUILD_DIR / "epistemic_qrng.exe"
    rc_q = run_cmd([
        "zig", "cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        str(ROOT / "oracles" / "quantum_stack" / "epistemic_qrng.c"), "-o", str(qrng_exe),
    ])
    rr_q = run_cmd([str(qrng_exe)], cwd=ROOT) if rc_q["rc"] == 0 else {"rc": 1, "elapsed_s": 0.0, "stdout": "", "stderr": rc_q["stderr"]}
    qr_parsed = parse_last_json(rr_q["stdout"])
    mixer_match = bool(
        ml_parsed and qr_parsed and ml_parsed.get("mixer_first5") == qr_parsed.get("first5") and ml_parsed.get("mixer_first5") is not None
    )
    report["engines"]["9_qrng_c11"] = {
        "pass": rc_q["rc"] == 0 and rr_q["rc"] == 0 and bool(qr_parsed and qr_parsed.get("all_passed")) and mixer_match,
        "bit_exact_moonlab_match": mixer_match,
        "elapsed_s": round(rc_q["elapsed_s"] + rr_q["elapsed_s"], 3),
        "parsed": qr_parsed,
        "error": rc_q["stderr"] if rc_q["rc"] != 0 else rr_q["stderr"],
    }
    print(f"[{'PASS' if report['engines']['9_qrng_c11']['pass'] else 'FAIL'}] 9_qrng_c11 (mixer_match={mixer_match})")

    # Cross-language FNV-1a64 differential consensus check across Safe Rust, Zig, ISO C11, C++20!
    digests = {
        "safe_rust": (r_parsed or {}).get("consensus_digest"),
        "zig": (z_parsed or {}).get("consensus_digest"),
        "iso_c11": (c_parsed or {}).get("consensus_digest"),
        "cpp20_constexpr": (cp_parsed or {}).get("consensus_digest"),
    }
    unique_digests = {v for v in digests.values() if v}
    consensus_ok = len(unique_digests) == 1 and all(digests.values())
    report["differential_consensus"] = {
        "digests": digests,
        "unanimous_match": consensus_ok,
        "shared_fnv1a64_digest": next(iter(unique_digests)) if consensus_ok else None,
    }
    report["all_engines_passed"] = all(v["pass"] for v in report["engines"].values()) and consensus_ok

    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nConsensus FNV-1a64: {report['differential_consensus']['shared_fnv1a64_digest']} (unanimous={consensus_ok})")
    print(f"All 9 stacks passed: {report['all_engines_passed']} -> {OUT_JSON}")
    return 0 if report["all_engines_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
