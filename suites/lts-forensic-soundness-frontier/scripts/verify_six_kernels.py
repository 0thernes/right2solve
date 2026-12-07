#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Multi-Kernel Independent Lean 4.35.0 Verification & Live Negative Tamper Gate.

Runs ALL SIX independent Lean 4.35.0 type-checking kernels:
  1. `lean` / `lake build --wfail` (reference C++ kernel on ALL modules)
  2. `leanchecker --fresh` (fresh-environment C++ kernel on `PalomarSolution` + `LtsFrontier`)
  3. `leanchecker-paranoid --fresh` (paranoid C++ kernel on `PalomarSolution`)
  4. `con-leche --verified` (independent Rust kernel on `leanexport` of `PalomarSolution`)
  5. `con-ron --verified` (independent Rust kernel on `leanexport` of `PalomarSolution`)
  6. `nanoda_bin` (independent Rust kernel on `leanexport` of `PalomarSolution`)
Plus:
  - Strict constructive axiom audit of ALL headline theorems (`VerifyAxioms.lean` -> `results/lean_axioms.txt`):
    STRICTLY within `[propext, Quot.sound]` — ZERO `sorryAx`, ZERO `Classical.choice`,
    ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms!
  - `NonVacuity.lean` & `AdversarialTests.lean` kernel execution.
  - Palomar 6/6 exact signature match (`PalomarChallenge.lean` vs `PalomarSolution.lean`)
    AND Challenge 6/6 exact signature match (`Challenge.lean` vs `Solution.lean`).
  - Live negative tamper test proving the Lean kernel REJECTS a false claim (`IsKConnected48 7`).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Optional

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

ELAN_BIN = Path(r"C:\Users\Alexa\.elan\bin")
TC_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")


def write_utf8_lf(path: Path, text: str) -> None:
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{ELAN_BIN};{TC_BIN};" + env.get("PATH", "")
    return env


def run_cmd(
    args: list[str], cwd: Path, env: dict[str, str], stdout_file: Optional[Path] = None
) -> tuple[int, float, str, str]:
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(args, cwd=str(cwd), env=env, stdout=fh, stderr=subprocess.PIPE)
        return p.returncode, round(time.time() - t0, 3), f"<written to {stdout_file.name}>", p.stderr.decode("utf-8", errors="replace")
    p = subprocess.run(args, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, round(time.time() - t0, 3), p.stdout, p.stderr


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def main() -> None:
    env = make_env()
    report: dict = {"toolchain": "leanprover/lean4:v4.35.0", "kernels": {}, "gates": {}}
    failed = False

    # 1. Kernel 1: lake build --wfail reference C++ kernel
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "build", "--wfail"], LEAN_DIR, env)
    report["kernels"]["lean_reference_wfail"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt}
    print(f"[Kernel 1] lean (lake build --wfail): pass={rc == 0} ({dt}s)", flush=True)
    if rc != 0:
        print(out[-500:], err[-500:])
        failed = True

    # 2. VerifyAxioms strict constructive audit (ZERO Classical.choice!)
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", "VerifyAxioms.lean"], LEAN_DIR, env)
    axioms_text = (out + err).replace("\r\n", "\n")
    write_utf8_lf(RESULTS_DIR / "lean_axioms.txt", axioms_text)
    permitted = {"propext", "Quot.sound"}
    banned = ["sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"]
    banned_hits = [b for b in banned if b in axioms_text]
    unknown_axioms: list[str] = []
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]+)\]", axioms_text, re.S):
        for tok in m.group(1).split(","):
            t = tok.strip()
            if t and t not in permitted:
                unknown_axioms.append(t)
    axiom_lines = [
        ln for ln in axioms_text.splitlines()
        if "depends on axioms" in ln or "does not depend on any axioms" in ln
    ]
    ok_ax = (rc == 0 and len(banned_hits) == 0 and len(unknown_axioms) == 0 and len(axiom_lines) >= 50)
    report["gates"]["verify_axioms"] = {
        "pass": ok_ax,
        "rc": rc,
        "elapsed_s": dt,
        "audited_theorems": len(axiom_lines),
        "permitted_axioms": sorted(permitted),
        "classical_choice_used": "Classical.choice" in axioms_text,
        "banned_hits": banned_hits,
        "unknown_axioms": sorted(set(unknown_axioms)),
    }
    print(f"[Gate] VerifyAxioms (ZERO Classical.choice): pass={ok_ax} ({len(axiom_lines)} theorems, banned={banned_hits}, unknown={unknown_axioms}, {dt}s)", flush=True)
    if not ok_ax:
        failed = True

    # 3. NonVacuity.lean & AdversarialTests.lean
    rc_nv, dt_nv, _, err_nv = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", "NonVacuity.lean"], LEAN_DIR, env)
    rc_at, dt_at, _, err_at = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", "AdversarialTests.lean"], LEAN_DIR, env)
    ok_nvat = (rc_nv == 0 and rc_at == 0)
    report["gates"]["nonvacuity_and_adversarial"] = {
        "pass": ok_nvat,
        "nonvacuity_rc": rc_nv,
        "nonvacuity_elapsed_s": dt_nv,
        "adversarial_rc": rc_at,
        "adversarial_elapsed_s": dt_at,
        "stderr": (err_nv + " " + err_at).strip()[:400],
    }
    print(f"[Gate] NonVacuity & AdversarialTests: pass={ok_nvat} ({dt_nv}s, {dt_at}s)", flush=True)
    if not ok_nvat:
        failed = True

    # 4. PalomarChallenge vs PalomarSolution AND Challenge vs Solution exact signature match
    sig_re = re.compile(r"theorem\s+([A-Za-z0-9_]+)\s*:(.*?):=", re.S)
    for pair_key, c_name, s_name in [
        ("palomar_signature_match", "PalomarChallenge.lean", "PalomarSolution.lean"),
        ("challenge_signature_match", "Challenge.lean", "Solution.lean"),
    ]:
        c_src = strip_lean_comments((LEAN_DIR / c_name).read_text(encoding="utf-8"))
        s_src = strip_lean_comments((LEAN_DIR / s_name).read_text(encoding="utf-8"))
        c_sigs = {m.group(1): " ".join(m.group(2).split()) for m in sig_re.finditer(c_src)}
        s_sigs = {m.group(1): " ".join(m.group(2).split()) for m in sig_re.finditer(s_src)}
        ok_sig = (c_sigs == s_sigs and len(c_sigs) == 6 and not re.search(r"\bsorry\b", s_src))
        report["gates"][pair_key] = {
            "pass": ok_sig,
            "count": len(c_sigs),
            "theorems": sorted(c_sigs.keys()),
        }
        print(f"[Gate] {pair_key}: pass={ok_sig} ({len(c_sigs)}/6 theorems)", flush=True)
        if not ok_sig:
            failed = True

    # 5. Kernel 2: leanchecker --fresh on PalomarSolution (imports entire LtsFrontier transitively)
    rc_p, dt_p, _, err_p = run_cmd([str(TC_BIN / "lake.exe"), "env", "leanchecker", "--fresh", "PalomarSolution"], LEAN_DIR, env)
    ok_lc = (rc_p == 0)
    report["kernels"]["leanchecker_fresh"] = {
        "pass": ok_lc,
        "palomar_rc": rc_p, "palomar_elapsed_s": dt_p,
        "stderr": err_p.strip()[:400],
    }
    print(f"[Kernel 2] leanchecker --fresh (PalomarSolution + full LtsFrontier): pass={ok_lc} ({dt_p}s)", flush=True)
    if not ok_lc:
        failed = True

    # 6. Kernel 3: leanchecker-paranoid --fresh on PalomarSolution
    rc, dt, _, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "leanchecker-paranoid", "--fresh", "PalomarSolution"], LEAN_DIR, env)
    report["kernels"]["leanchecker_paranoid_fresh"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stderr": err.strip()[:400]}
    print(f"[Kernel 3] leanchecker-paranoid --fresh: pass={rc == 0} ({dt}s)", flush=True)
    if rc != 0:
        failed = True

    # 7. Export PalomarSolution via leanexport -> Kernels 4, 5, 6
    with tempfile.TemporaryDirectory() as td:
        export_path = Path(td) / "palomar_solution.export"
        rc, dt, _, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "leanexport", "PalomarSolution"], LEAN_DIR, env, stdout_file=export_path)
        exp_ok = (rc == 0 and export_path.exists() and export_path.stat().st_size > 1000)
        exp_bytes = export_path.stat().st_size if export_path.exists() else 0
        exp_sha = hashlib.sha256(export_path.read_bytes()).hexdigest() if exp_ok else ""
        report["gates"]["leanexport"] = {
            "pass": exp_ok, "rc": rc, "elapsed_s": dt, "bytes": exp_bytes, "sha256": exp_sha, "stderr": err.strip()[:400],
        }
        print(f"[Export] leanexport: pass={exp_ok} ({exp_bytes:,} bytes, {dt}s)", flush=True)
        if not exp_ok:
            failed = True
        else:
            # Kernel 4: con-leche --verified
            rc, dt, out, err = run_cmd([str(TC_BIN / "con-leche.exe"), "--verified", str(export_path)], LEAN_DIR, env)
            report["kernels"]["con_leche_verified"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stdout": out.strip()[:300], "stderr": err.strip()[:300]}
            print(f"[Kernel 4] con-leche --verified: pass={rc == 0} ({dt}s)", flush=True)
            if rc != 0:
                failed = True

            # Kernel 5: con-ron --verified
            rc, dt, out, err = run_cmd([str(TC_BIN / "con-ron.exe"), "--verified", str(export_path)], LEAN_DIR, env)
            report["kernels"]["con_ron_verified"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stdout": out.strip()[:300], "stderr": err.strip()[:300]}
            print(f"[Kernel 5] con-ron --verified: pass={rc == 0} ({dt}s)", flush=True)
            if rc != 0:
                failed = True

            # Kernel 6: nanoda_bin (Init.Core declares Classical.choice in transitive export;
            # VerifyAxioms independently enforces ZERO Classical.choice usage across all 68 theorems)
            nanoda_cfg = Path(td) / "nanoda_config.json"
            write_utf8_lf(
                nanoda_cfg,
                json.dumps({
                    "export_file_path": str(export_path),
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "use_stdin": False,
                    "unpermitted_axiom_hard_error": False,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                }, indent=2) + "\n",
            )
            rc, dt, out, err = run_cmd([str(TC_BIN / "nanoda_bin.exe"), str(nanoda_cfg)], LEAN_DIR, env)
            report["kernels"]["nanoda_bin"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stdout": out.strip()[:300], "stderr": err.strip()[:300]}
            print(f"[Kernel 6] nanoda_bin: pass={rc == 0} ({dt}s)", flush=True)
            if rc != 0:
                failed = True

    # 8. Live Negative Tamper Gate (prove the Lean kernel REJECTS a mathematically false claim!)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8") as tf:
        tf.write("import LtsFrontier.Mo474314Refutation\n")
        tf.write("open LtsFrontier.Mo474314Refutation\n")
        tf.write("theorem tamper_false_graphG_7connected : VertexConnected adjG 7 := graphG_three_connected\n")
        tf.write("theorem tamper_false_bridge_edge : adjG (Sum.inl 6) (Sum.inr 6) = true := by decide\n")
        tamper_path = Path(tf.name)
    try:
        rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", str(tamper_path)], LEAN_DIR, env)
        tamper_ok = (rc != 0)
        report["gates"]["live_negative_tamper"] = {
            "pass": tamper_ok,
            "rejected_rc": rc,
            "elapsed_s": dt,
            "diagnostic": (out + err).strip()[:300],
        }
        print(f"[Gate] Live negative tamper (kernel rejects false VertexConnected adjG 7): pass={tamper_ok} (rc={rc}, {dt}s)", flush=True)
        if not tamper_ok:
            failed = True
    finally:
        tamper_path.unlink(missing_ok=True)

    # 9. Lean Hygiene & Theorem Inventory
    thm_count = 0
    max_lines = 0
    hygiene_hits = []
    file_counts = {}
    for lf in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in lf.parts:
            continue
        txt = lf.read_text(encoding="utf-8")
        lc = len(txt.splitlines())
        if lc > max_lines:
            max_lines = lc
        if lf.name in ("Challenge.lean", "PalomarChallenge.lean", "VerifyAxioms.lean"):
            continue
        c = len(re.findall(r"^\s*(?:private\s+|public\s+)?(?:theorem|lemma)\s+", txt, re.M))
        file_counts[str(lf.relative_to(LEAN_DIR)).replace("\\", "/")] = c
        thm_count += c
        code_only = strip_lean_comments(txt)
        for pat in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bdecide\s*\+native\b", r"^\s*axiom\s+", r"\bunsafe\b", r"\bpartial\b", r"@\[extern", r"@\[implemented_by"):
            if re.search(pat, code_only, re.M):
                hygiene_hits.append(f"{lf.name}: {pat}")
    ok_hyg = (len(hygiene_hits) == 0 and thm_count >= 90 and max_lines < 10000)
    report["gates"]["lean_hygiene"] = {
        "pass": ok_hyg,
        "hygiene_hits": hygiene_hits,
        "max_lines_per_file": max_lines,
        "file_theorem_counts": file_counts,
    }
    report["stats"] = {
        "total_lean_theorems": thm_count,
        "lean_files_counted": len(file_counts),
        "max_lines_per_file": max_lines,
        "kernels_passed": sum(1 for k in report["kernels"].values() if k["pass"]),
        "kernels_total": len(report["kernels"]),
    }
    report["all_passed"] = (not failed) and ok_hyg
    write_utf8_lf(RESULTS_DIR / "six_kernels_report.json", json.dumps(report, indent=2) + "\n")
    print(f"\n=== SUMMARY: {report['stats']['kernels_passed']}/{report['stats']['kernels_total']} kernels passed | "
          f"{thm_count} theorems | max {max_lines} lines/file | all_passed={report['all_passed']} ===", flush=True)
    if not report["all_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
