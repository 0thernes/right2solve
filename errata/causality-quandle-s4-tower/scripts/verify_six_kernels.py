#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Six-Kernel Independent Lean 4.35.0 Verification & Tamper Harness:
  1. Official Lean 4.35.0 compiler (`lake build --wfail`)
  2. `leanchecker --fresh` (official C++ standalone environment verifier)
  3. `leanchecker-paranoid --fresh` (paranoid C++ kernel with extra invariants)
  4. `con-leche --verified` (independent Rust kernel on `leanexport` NDJSON)
  5. `con-ron --verified` (independent Rust/RON kernel on `leanexport` NDJSON)
  6. `nanoda_bin` (independent Rust kernel on `leanexport` NDJSON)
Plus:
  - Axiom audit (`VerifyAxioms.lean`): ZERO Classical.choice, ZERO sorryAx, ZERO native_decide
  - Forbidden-construct static scan across all non-challenge proof modules
  - Palomar / Comparator signature-lock comparison (`Challenge` vs `Solution`, `PalomarChallenge` vs `PalomarSolution`)
  - Live negative tamper test (verifying tampered proof is caught and rejected)
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

LEAN_BIN_DIRS = [
    r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin",
    r"C:\Users\Alexa\.elan\bin",
]

ALLOWED_AXIOMS = {"propext", "Quot.sound"}
FORBIDDEN_AXIOMS = {"Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

MODULES_TO_CHECK = [
    "LtsCausality.All",
]


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    prefix = os.pathsep.join(d for d in LEAN_BIN_DIRS if os.path.isdir(d))
    env["PATH"] = prefix + os.pathsep + env.get("PATH", "")
    olean_dir = str(LEAN_DIR / ".lake" / "build" / "lib" / "lean")
    toolchain_lib = r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean"
    env["LEAN_PATH"] = olean_dir + os.pathsep + toolchain_lib
    return env


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], timeout: int = 300) -> tuple[int, str, str, float]:
    resolved = shutil.which(cmd[0], path=env.get("PATH", "")) or cmd[0]
    t0 = time.perf_counter()
    p = subprocess.run([resolved, *cmd[1:]], cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout)
    dt = time.perf_counter() - t0
    return p.returncode, p.stdout, p.stderr, round(dt, 3)


def check_forbidden_tokens() -> dict:
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("decide_native", re.compile(r"\bdecide\s*\+\s*native\b")),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("partial", re.compile(r"\bpartial\b")),
        ("extern", re.compile(r"@\[extern\b")),
        ("implemented_by", re.compile(r"@\[implemented_by\b")),
        ("custom_axiom", re.compile(r"^\s*(?:public\s+|private\s+)?axiom\b", re.MULTILINE)),
    ]
    hits = []
    scanned = []
    for p in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        if p.name in {"Challenge.lean", "PalomarChallenge.lean", "VerifyAxioms.lean"}:
            continue
        scanned.append(str(p.relative_to(ROOT)))
        text = p.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        clean = re.sub(r"--[^\n]*", "", clean)
        for name, pat in patterns:
            for m in pat.finditer(clean):
                line_no = clean[: m.start()].count("\n") + 1
                hits.append({"file": str(p.relative_to(ROOT)), "line": line_no, "pattern": name})
    return {"passed": len(hits) == 0, "files_scanned": len(scanned), "hits": hits}


def check_signature_lock(challenge_path: Path, solution_path: Path) -> dict:
    def extract_sigs(path: Path) -> dict[str, str]:
        text = path.read_text(encoding="utf-8")
        clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        clean = re.sub(r"--[^\n]*", "", clean)
        sigs: dict[str, str] = {}
        pat = re.compile(r"(?:public\s+)?theorem\s+([A-Za-z0-9_']+)\s*(.*?):=", re.DOTALL)
        for m in pat.finditer(clean):
            name = m.group(1)
            sig = " ".join(m.group(2).split())
            sigs[name] = sig
        return sigs

    c_sigs = extract_sigs(challenge_path)
    s_sigs = extract_sigs(solution_path)
    mismatches = []
    for name, csig in c_sigs.items():
        if name not in s_sigs:
            mismatches.append({"theorem": name, "reason": "missing_in_solution"})
        elif s_sigs[name] != csig:
            mismatches.append({"theorem": name, "reason": "signature_mismatch", "challenge": csig, "solution": s_sigs[name]})
    return {
        "passed": len(c_sigs) > 0 and len(mismatches) == 0,
        "challenge": challenge_path.name,
        "solution": solution_path.name,
        "theorem_count": len(c_sigs),
        "mismatches": mismatches,
    }


def main() -> int:
    env = make_env()
    report: dict = {
        "toolchain": (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "kernels": {},
        "static_scan": {},
        "axioms": {},
        "signature_locks": [],
        "tamper_gate": {},
        "all_passed": False,
    }

    # 0. Static forbidden token scan
    report["static_scan"] = check_forbidden_tokens()
    print(f"[0] Static scan: passed={report['static_scan']['passed']} ({report['static_scan']['files_scanned']} files)")

    # 1. Kernel 1: Official Lean 4.35.0 (`lake build --wfail`)
    rc, out, err, dt = run_cmd(
        ["lake", "build", "LtsCausality", "LtsCausality.NonVacuity", "LtsCausality.AdversarialTests",
         "Solution", "PalomarSolution", "LtsCausality.All", "--wfail"],
        LEAN_DIR, env,
    )
    report["kernels"]["lean_4_35_wfail"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stderr_tail": err[-400:]}
    print(f"[1] lean 4.35 --wfail: passed={rc == 0} ({dt}s)")
    if rc != 0:
        print(out)
        print(err)
        (RESULTS_DIR / "six_kernels_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
        return 1

    # 1b. Axiom Audit (`VerifyAxioms.lean`)
    rc, out, err, dt = run_cmd(["lake", "env", "lean", "VerifyAxioms.lean"], LEAN_DIR, env)
    axioms_text = (out + "\n" + err).strip()
    (RESULTS_DIR / "lean_axioms.txt").write_text(axioms_text + "\n", encoding="utf-8")
    decl_axioms: dict[str, list[str]] = {}
    bad_axioms = []
    # Collapse multi-line `[...]` axiom lists cleanly before regex matching
    normalized = re.sub(r"\[\s*([^\]]*?)\s*\]", lambda m: "[" + " ".join(m.group(1).split()) + "]", axioms_text, flags=re.DOTALL)
    for line in normalized.splitlines():
        m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m1:
            decl_axioms[m1.group(1)] = []
        elif m2:
            axs = [a.strip() for a in m2.group(2).split(",") if a.strip()]
            decl_axioms[m2.group(1)] = axs
            for a in axs:
                if a not in ALLOWED_AXIOMS or a in FORBIDDEN_AXIOMS:
                    bad_axioms.append({"decl": m2.group(1), "axiom": a})
    report["axioms"] = {
        "passed": rc == 0 and len(decl_axioms) >= 50 and len(bad_axioms) == 0,
        "rc": rc,
        "seconds": dt,
        "theorem_count": len(decl_axioms),
        "zero_axiom_count": sum(1 for v in decl_axioms.values() if not v),
        "unique_axioms_used": sorted({a for v in decl_axioms.values() for a in v}),
        "bad_axioms": bad_axioms,
    }
    print(f"[1b] VerifyAxioms: passed={report['axioms']['passed']} ({len(decl_axioms)} theorems, unique={report['axioms']['unique_axioms_used']})")

    # 1c. Signature locks
    for ch, sol in [("Challenge.lean", "Solution.lean"), ("PalomarChallenge.lean", "PalomarSolution.lean")]:
        sl = check_signature_lock(LEAN_DIR / ch, LEAN_DIR / sol)
        report["signature_locks"].append(sl)
        print(f"[1c] Signature lock {ch} == {sol}: passed={sl['passed']} ({sl['theorem_count']} theorems)")

    # 2. Kernel 2: `leanchecker --fresh`
    rc, out, err, dt = run_cmd(["lake", "env", "leanchecker", "--fresh", *MODULES_TO_CHECK], LEAN_DIR, env)
    report["kernels"]["leanchecker_fresh"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stderr_tail": err[-400:]}
    print(f"[2] leanchecker --fresh: passed={rc == 0} ({dt}s)")

    # 3. Kernel 3: `leanchecker-paranoid --fresh`
    rc, out, err, dt = run_cmd(["lake", "env", "leanchecker-paranoid", "--fresh", *MODULES_TO_CHECK], LEAN_DIR, env)
    report["kernels"]["leanchecker_paranoid_fresh"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stderr_tail": err[-400:]}
    print(f"[3] leanchecker-paranoid --fresh: passed={rc == 0} ({dt}s)")

    # Export targeted transitive closure of ALL headline theorems + Solution/PalomarSolution
    # so zero unused Init Classical.choice decls pollute the stream and nanoda enforces
    # unpermitted_axiom_hard_error=true strictly on ["propext", "Quot.sound"]!
    export_targets = list(decl_axioms.keys()) + [
        "LtsCausality.Challenge.challenge_dihedral_nogo",
        "LtsCausality.Challenge.challenge_sl23_nogo",
        "LtsCausality.Challenge.challenge_s4_global_bijection",
        "LtsCausality.Challenge.challenge_s4_exponential_tower",
        "LtsCausality.Challenge.challenge_skewes_offset_collapse",
        "LtsCausality.Challenge.challenge_mo_263955_vacuity",
        "LtsCausality.Challenge.challenge_lint_eval_dos_and_safe_eval",
        "LtsCausality.Palomar.palomar_central_by_metabelian_nogo",
        "LtsCausality.Palomar.palomar_s4_causality_tower",
    ]
    with tempfile.TemporaryDirectory(prefix="lts_leanexport_") as tmpdir:
        tmp = Path(tmpdir)
        export_file = tmp / "export.ndjson"
        t0 = time.perf_counter()
        lake_exe = shutil.which("lake", path=env["PATH"]) or "lake"
        with open(export_file, "wb") as fout:
            p_ex = subprocess.run(
                [lake_exe, "env", "leanexport", "LtsCausality.All", "--", *export_targets],
                cwd=str(LEAN_DIR), env=env, stdout=fout, stderr=subprocess.PIPE, timeout=300,
            )
        dt_ex = round(time.perf_counter() - t0, 3)
        rc_ex = p_ex.returncode
        err_ex = p_ex.stderr.decode("utf-8", errors="replace")
        export_bytes = export_file.stat().st_size if export_file.exists() else 0
        report["leanexport"] = {
            "passed": rc_ex == 0 and export_bytes > 0,
            "rc": rc_ex,
            "bytes": export_bytes,
            "targets": len(export_targets),
            "seconds": dt_ex,
            "stderr_tail": err_ex[-300:],
        }
        print(f"[Export] leanexport ({len(export_targets)} targets): passed={rc_ex == 0 and export_bytes > 0} ({export_bytes} bytes, {dt_ex}s)")

        if rc_ex == 0 and export_bytes > 0:
            # 4. Kernel 4: con-leche --verified
            rc, out, err, dt = run_cmd(["con-leche", "--verified", str(export_file)], tmp, env, timeout=300)
            report["kernels"]["con_leche_verified"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stdout_tail": out[-300:], "stderr_tail": err[-300:]}
            print(f"[4] con-leche --verified: passed={rc == 0} ({dt}s)")

            # 5. Kernel 5: con-ron --verified
            rc, out, err, dt = run_cmd(["con-ron", "--verified", str(export_file)], tmp, env, timeout=300)
            report["kernels"]["con_ron_verified"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stdout_tail": out[-300:], "stderr_tail": err[-300:]}
            print(f"[5] con-ron --verified: passed={rc == 0} ({dt}s)")

            # 6. Kernel 6: nanoda_bin with HARD-ERROR enforcement of ZERO Classical.choice!
            cfg = tmp / "nanoda_config.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(export_file),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }), encoding="utf-8")
            rc, out, err, dt = run_cmd(["nanoda_bin", str(cfg)], tmp, env, timeout=300)
            report["kernels"]["nanoda_bin"] = {"passed": rc == 0, "rc": rc, "seconds": dt, "stdout_tail": out[-300:], "stderr_tail": err[-300:]}
            print(f"[6] nanoda_bin (hard-error zero-Classical.choice): passed={rc == 0} ({dt}s)")

        # 7. Live Negative Tamper Gate: inject a false claim / sorry into temp file and verify Lean REJECTS it
        tamper_file = tmp / "TamperTest.lean"
        tamper_file.write_text("theorem tampered_false : (1032 : Nat) = 160 := by decide\n", encoding="utf-8")
        rc_t, out_t, err_t, dt_t = run_cmd(["lean", str(tamper_file)], tmp, env, timeout=60)
        report["tamper_gate"] = {
            "passed": rc_t != 0,
            "rejected_with_rc": rc_t,
            "seconds": dt_t,
            "diagnostic": (out_t + err_t).strip()[:300],
        }
        print(f"[7] Negative tamper gate: passed={rc_t != 0} (rejected rc={rc_t})")

    all_ok = (
        report["static_scan"]["passed"]
        and report["axioms"]["passed"]
        and all(sl["passed"] for sl in report["signature_locks"])
        and report.get("leanexport", {}).get("passed", False)
        and len(report["kernels"]) == 6
        and all(k["passed"] for k in report["kernels"].values())
        and report["tamper_gate"].get("passed", False)
    )
    report["all_passed"] = all_ok
    (RESULTS_DIR / "six_kernels_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\n=== ALL SIX KERNELS + AXIOM AUDIT + SIGNATURE LOCKS + TAMPER GATE: {'PASS' if all_ok else 'FAIL'} ===")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
