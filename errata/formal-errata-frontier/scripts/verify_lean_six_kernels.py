#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Run all 6 Lean 4.35.0 independent kernels + zero-choice axiom audit + negative tamper test.

Kernels verified:
  1. Primary Lean 4.35.0 kernel (`lake build` + `VerifyAxioms.lean`)
  2. Independent C++ `leanchecker --fresh`
  3. Independent C++ `leanchecker-paranoid --fresh`
  4. `leanexport` + Rust kernel `nanoda_bin`
  5. `leanexport` + verified kernel `con-leche --verified`
  6. `leanexport` + verified kernel `con-ron --verified`
  + Live negative tamper test confirming the Lean kernel rejects false theorems.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

ELAN_BIN = Path.home() / ".elan" / "bin"
LAKE = (
    str(ELAN_BIN / ("lake.exe" if os.name == "nt" else "lake"))
    if (ELAN_BIN / ("lake.exe" if os.name == "nt" else "lake")).exists()
    else "lake"
)
# Strictly zero Classical.choice across ALL exported theorems!
ALLOWED_THEOREM_AXIOMS = {"propext", "Quot.sound"}


def lake_cmd(*args: str) -> list[str]:
    return [LAKE, "env", *args]


def run_step(
    label: str, cmd: list[str], cwd: Path, stdout_path: Path | None = None
) -> tuple[float, str]:
    t0 = time.perf_counter()
    if stdout_path is not None:
        with open(stdout_path, "wb") as fout:
            proc = subprocess.run(cmd, cwd=str(cwd), stdout=fout, stderr=subprocess.PIPE)
        err = proc.stderr.decode("utf-8", errors="replace")
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            raise RuntimeError(f"[{label}] FAILED (rc={proc.returncode}): {err}")
        return dt, err
    proc = subprocess.run(cmd, cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out = proc.stdout.decode("utf-8", errors="replace")
    err = proc.stderr.decode("utf-8", errors="replace")
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"[{label}] FAILED (rc={proc.returncode}):\nSTDOUT:\n{out}\nSTDERR:\n{err}"
        )
    return dt, out


def main() -> None:
    report: dict[str, object] = {
        "toolchain": "leanprover/lean4:v4.35.0",
        "zero_mathlib": True,
        "classical_choice_forbidden": True,
        "kernels": {},
    }

    # 1. Primary kernel: lake build
    dt_build, _ = run_step("lake_build", [LAKE, "build"], LEAN_DIR)
    print(f"[1/7] lake build: PASS ({dt_build:.2f}s)", flush=True)

    # 2. Axiom audit via VerifyAxioms.lean
    dt_ax, ax_out = run_step("VerifyAxioms", lake_cmd("lean", "VerifyAxioms.lean"), LEAN_DIR)
    (RESULTS_DIR / "lean_axioms.txt").write_text(ax_out, encoding="utf-8")

    normalized = re.sub(r"\n\s+", " ", ax_out)
    checked_theorems = 0
    found_axioms: set[str] = set()
    for line in normalized.splitlines():
        line = line.strip()
        if not line:
            continue
        if "does not depend on any axioms" in line:
            checked_theorems += 1
        elif "depends on axioms:" in line:
            checked_theorems += 1
            m = re.search(r"\[([^\]]*)\]", line)
            assert m, f"Unparseable axiom line: {line}"
            axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
            for a in axs:
                found_axioms.add(a)
                if a not in ALLOWED_THEOREM_AXIOMS:
                    raise AssertionError(
                        f"FORBIDDEN AXIOM '{a}' (zero Classical.choice enforced!) in: {line}"
                    )
        else:
            raise AssertionError(f"Unexpected output from VerifyAxioms.lean: {line}")
    assert checked_theorems >= 55, f"Expected >= 55 audited theorems, got {checked_theorems}"
    print(
        f"[2/7] VerifyAxioms.lean: PASS ({checked_theorems} theorems audited, "
        f"axioms={sorted(found_axioms)}, zero Classical.choice, {dt_ax:.2f}s)",
        flush=True,
    )
    report["kernels"]["lean4_primary"] = {
        "status": "PASS",
        "build_seconds": round(dt_build, 2),
        "axioms_seconds": round(dt_ax, 2),
        "audited_theorems": checked_theorems,
        "observed_axioms": sorted(found_axioms),
    }

    # 3. Independent C++ leanchecker --fresh on PalomarSolution
    dt_lc, _ = run_step("leanchecker", lake_cmd("leanchecker", "--fresh", "PalomarSolution"), LEAN_DIR)
    print(f"[3/7] leanchecker --fresh PalomarSolution: PASS ({dt_lc:.2f}s)", flush=True)
    report["kernels"]["leanchecker"] = {"status": "PASS", "seconds": round(dt_lc, 2)}

    # 4. Independent C++ leanchecker-paranoid --fresh on PalomarSolution
    dt_lcp, _ = run_step(
        "leanchecker-paranoid",
        lake_cmd("leanchecker-paranoid", "--fresh", "PalomarSolution"),
        LEAN_DIR,
    )
    print(f"[4/7] leanchecker-paranoid --fresh PalomarSolution: PASS ({dt_lcp:.2f}s)", flush=True)
    report["kernels"]["leanchecker_paranoid"] = {"status": "PASS", "seconds": round(dt_lcp, 2)}

    # 5. Export exact transitive dependency cone of all flagship theorems via leanexport
    export_roots = [
        "Palomar.main_e1_order_invariant_collapse_tw0",
        "Palomar.main_e2_e3_polarity_duality_and_cyclotomic",
        "Palomar.main_e4_manin_repair_and_bounds",
        "Palomar.main_e5_bost_topology_repair",
        "Palomar.main_e6_holyhedron_repair",
        "Palomar.main_e7_e8_lint_and_placeholder_soundness",
        "Palomar.main_e9_quantum_sic_and_purity",
        "Palomar.main_link8_syntax_hazards",
        "Palomar.main_link9_diophantine_frontier",
        "LTSFormalErrata.OrderInvariantRepair.shadowed_semantics_every_sentence_invariant",
        "LTSFormalErrata.OrderInvariantRepair.shadowed_phi_false_disproof_fin2",
        "LTSFormalErrata.PolarityCollapse.cyclotomic_eval_n12",
        "LTSFormalErrata.NonVacuity.link1_concrete_collapse_witness",
        "LTSFormalErrata.NonVacuity.discrete_one_t1_connected",
        "LTSFormalErrata.AdversarialTests.adv_e1_order_flip",
        "LTSFormalErrata.AdversarialTests.adv_e5_t1_fin2_not_connected",
        "LTSFormalErrata.AdversarialTests.adv_e6_wraparound_cases",
        "LTSFormalErrata.AdversarialTests.adv_e7_oceanswave_caught",
    ]
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_path = Path(tmpdir) / "PalomarSolution.export"
        dt_exp, _ = run_step(
            "leanexport",
            lake_cmd("leanexport", "PalomarSolution", "--", *export_roots),
            LEAN_DIR,
            stdout_path=exp_path,
        )
        exp_bytes = exp_path.stat().st_size
        print(
            f"[5/7] leanexport PalomarSolution ({len(export_roots)} roots): "
            f"PASS ({exp_bytes:,} bytes, {dt_exp:.2f}s)",
            flush=True,
        )

        cfg_path = Path(tmpdir) / "nanoda_config.json"
        cfg_path.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp_path),
                    "use_stdin": False,
                    "permitted_axioms": ["propext", "Quot.sound"],
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_decl_names": [],
                }
            ),
            encoding="utf-8",
        )
        dt_nan, _ = run_step("nanoda_bin", lake_cmd("nanoda_bin", str(cfg_path)), LEAN_DIR)
        print(f"[6a/7] nanoda_bin (permitted=[propext, Quot.sound]): PASS ({dt_nan:.2f}s)", flush=True)
        report["kernels"]["nanoda_bin"] = {
            "status": "PASS",
            "permitted_axioms": ["propext", "Quot.sound"],
            "seconds": round(dt_nan, 2),
        }

        dt_cl, _ = run_step("con-leche", lake_cmd("con-leche", "--verified", str(exp_path)), LEAN_DIR)
        print(f"[6b/7] con-leche --verified: PASS ({dt_cl:.2f}s)", flush=True)
        report["kernels"]["con_leche"] = {"status": "PASS", "seconds": round(dt_cl, 2)}

        dt_cr, _ = run_step("con-ron", lake_cmd("con-ron", "--verified", str(exp_path)), LEAN_DIR)
        print(f"[6c/7] con-ron --verified: PASS ({dt_cr:.2f}s)", flush=True)
        report["kernels"]["con_ron"] = {"status": "PASS", "seconds": round(dt_cr, 2)}

        report["export_bytes"] = exp_bytes
        report["export_roots"] = len(export_roots)
        report["export_seconds"] = round(dt_exp, 2)

    # 7. Live negative tamper test
    bad_code = (
        "import LTSFormalErrata\n"
        "theorem tampered_false_claim : LTSFormalErrata.OrderInvariantRepair.IsOrderInvariant "
        "LTSFormalErrata.OrderInvariantRepair.ltsPhi := by rfl\n"
    )
    proc_bad = subprocess.run(
        lake_cmd("lean", "--stdin"),
        cwd=str(LEAN_DIR),
        input=bad_code,
        text=True,
        capture_output=True,
    )
    assert proc_bad.returncode != 0, "CRITICAL: Lean kernel failed to reject tampered false theorem!"
    excerpt = (proc_bad.stdout or proc_bad.stderr).strip().splitlines()[0]
    print(f"[7/7] Negative tamper test: PASS (kernel rejected false claim with rc={proc_bad.returncode})", flush=True)
    report["negative_tamper_test"] = {
        "status": "PASS",
        "rejected_rc": proc_bad.returncode,
        "diagnostic_excerpt": excerpt,
    }

    (RESULTS_DIR / "six_kernel_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print("ALL 6 LEAN 4.35.0 KERNELS + ZERO-CHOICE AXIOM AUDIT + NEGATIVE TAMPER TEST PASSED!", flush=True)


if __name__ == "__main__":
    main()
