"""
Six-Kernel Independent Lean 4.35.0 Verification, Axiom Audit, Palomar Signature Parity
& Live Negative Tamper Suite for `lts-epistemic-collapse-frontier`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
"""
from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
TOOLCHAIN_BIN = pathlib.Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
RESULTS_DIR = ROOT / "data" / "verification"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)


def run_cmd(cmd: list[str], cwd: pathlib.Path, env: dict[str, str], stdout_path: pathlib.Path | None = None):
    if stdout_path is not None:
        with open(stdout_path, "wb") as fh:
            proc = subprocess.run(cmd, check=False, cwd=str(cwd), env=env, stdout=fh, stderr=subprocess.PIPE)
        return proc.returncode, "", proc.stderr.decode("utf-8", errors="replace")
    proc = subprocess.run(
        cmd, check=False, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return proc.returncode, proc.stdout, proc.stderr


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    olean_lib = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    lean_sys_lib = TOOLCHAIN_BIN.parent / "lib" / "lean"
    env["LEAN_PATH"] = f"{olean_lib}{os.pathsep}{lean_sys_lib}"
    return env


def static_hygiene_scan() -> dict:
    forbidden = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("decide_native", re.compile(r"decide\s+\+native")),
        ("unsafe", re.compile(r"^\s*(?:public\s+)?unsafe\b", re.MULTILINE)),
        ("partial", re.compile(r"^\s*(?:public\s+)?partial\b", re.MULTILINE)),
        ("extern", re.compile(r"@\[.*extern.*\]")),
        ("implemented_by", re.compile(r"@\[.*implemented_by.*\]")),
        ("custom_axiom", re.compile(r"^\s*(?:public\s+)?axiom\b", re.MULTILINE)),
    ]
    checked_files: list[str] = []
    violations: list[dict] = []
    excluded_challenges = {"Challenge.lean", "PalomarChallenge.lean"}
    for p in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(LEAN_DIR).as_posix()
        if rel in excluded_challenges:
            continue
        txt = p.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        checked_files.append(rel)
        for name, pat in forbidden:
            if pat.search(stripped):
                violations.append({"file": rel, "token": name})
    return {
        "checked_files": checked_files,
        "excluded_challenge_specs": sorted(excluded_challenges),
        "violations": violations,
        "ok": len(violations) == 0,
    }


def extract_theorem_signatures(path: pathlib.Path) -> dict[str, str]:
    txt = path.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    sigs: dict[str, str] = {}
    for m in re.finditer(r"theorem\s+([A-Za-z0-9_]+)\s*:(.*?):=", stripped, re.DOTALL):
        name = m.group(1)
        body = " ".join(m.group(2).split())
        sigs[name] = body
    return sigs


def check_palomar_and_challenge_parity() -> dict:
    ch_sigs = extract_theorem_signatures(LEAN_DIR / "Challenge.lean")
    sol_sigs = extract_theorem_signatures(LEAN_DIR / "Solution.lean")
    p_ch = extract_theorem_signatures(LEAN_DIR / "PalomarChallenge.lean")
    p_sol = extract_theorem_signatures(LEAN_DIR / "PalomarSolution.lean")
    assert ch_sigs and ch_sigs == sol_sigs, f"Challenge/Solution mismatch: {set(ch_sigs) ^ set(sol_sigs)}"
    assert p_ch and p_ch == p_sol, "PalomarChallenge/PalomarSolution mismatch!"
    return {
        "challenge_theorems_matched": len(ch_sigs),
        "palomar_theorems_matched": len(p_ch),
        "ok": True,
    }


def main() -> None:
    env = build_env()
    report: dict = {
        "project": "lts-epistemic-collapse-frontier",
        "toolchain": "leanprover/lean4:v4.35.0",
        "kernels": {},
    }

    # 0. Static hygiene & signature parity
    hygiene = static_hygiene_scan()
    report["static_hygiene"] = hygiene
    assert hygiene["ok"], f"Static hygiene violations: {hygiene['violations']}"

    parity = check_palomar_and_challenge_parity()
    report["signature_parity"] = parity

    # 1. Kernel 1: lake build --wfail
    print("[kernel 1/6] lake build --wfail ...", flush=True)
    t0 = time.time()
    rc, out, err = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "build", "--wfail"], LEAN_DIR, env)
    report["kernels"]["1_lean4_lake_build_wfail"] = {
        "rc": rc,
        "ok": rc == 0,
        "elapsed_s": round(time.time() - t0, 2),
    }
    assert rc == 0, f"lake build --wfail failed:\n{out}\n{err}"

    # 2. Verbatim #print axioms audit
    print("[axioms] Running VerifyAxioms.lean ...", flush=True)
    rc, ax_out, ax_err = run_cmd(
        [str(TOOLCHAIN_BIN / "lake.exe"), "env", str(TOOLCHAIN_BIN / "lean.exe"), "VerifyAxioms.lean"],
        LEAN_DIR,
        env,
    )
    assert rc == 0, f"VerifyAxioms failed:\n{ax_out}\n{ax_err}"
    ax_clean = ax_out.strip() + "\n"
    (LEAN_DIR / "AXIOMS_VERBATIM.txt").write_text(ax_clean, encoding="utf-8", newline="\n")
    (RESULTS_DIR / "verify_axioms.txt").write_text(ax_clean, encoding="utf-8", newline="\n")

    allowed_axioms = {"propext", "Quot.sound"}
    collapsed: list[str] = []
    for raw in ax_out.splitlines():
        if raw.startswith("'") or not collapsed:
            collapsed.append(raw.strip())
        else:
            collapsed[-1] += " " + raw.strip()

    axiom_records = []
    for line in collapsed:
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m0:
            axiom_records.append({"theorem": m0.group(1), "axioms": []})
            continue
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if m1:
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            bad = [a for a in axs if a not in allowed_axioms]
            assert not bad, f"FORBIDDEN AXIOM(S) {bad} in {m1.group(1)}!"
            axiom_records.append({"theorem": m1.group(1), "axioms": axs})

    assert len(axiom_records) >= 35, f"Expected >= 35 audited theorems, got {len(axiom_records)}"
    report["axiom_audit"] = {
        "theorems_audited": len(axiom_records),
        "allowed_axioms": sorted(allowed_axioms),
        "classical_choice_count": sum(1 for r in axiom_records if "Classical.choice" in r["axioms"]),
        "sorry_ax_count": sum(1 for r in axiom_records if "sorryAx" in r["axioms"]),
        "zero_axiom_count": sum(1 for r in axiom_records if len(r["axioms"]) == 0),
        "records": axiom_records,
        "ok": True,
    }
    print(
        f"  Audited {len(axiom_records)} theorems: "
        f"{report['axiom_audit']['zero_axiom_count']} zero-axiom, "
        f"0 Classical.choice, 0 sorryAx.",
        flush=True,
    )

    # 3. Kernel 2: leanchecker --fresh AllTargets
    print("[kernel 2/6] leanchecker --fresh AllTargets ...", flush=True)
    t0 = time.time()
    rc, out, err = run_cmd([str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "AllTargets"], LEAN_DIR, env)
    report["kernels"]["2_leanchecker_fresh"] = {
        "rc": rc,
        "ok": rc == 0,
        "target": "AllTargets",
        "elapsed_s": round(time.time() - t0, 2),
        "stderr": err.strip()[:300],
    }
    assert rc == 0, f"leanchecker --fresh failed:\n{out}\n{err}"

    # 4. Kernel 3: leanchecker-paranoid --fresh AllTargets
    print("[kernel 3/6] leanchecker-paranoid --fresh AllTargets ...", flush=True)
    t0 = time.time()
    rc, out, err = run_cmd(
        [str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "AllTargets"], LEAN_DIR, env
    )
    report["kernels"]["3_leanchecker_paranoid_fresh"] = {
        "rc": rc,
        "ok": rc == 0,
        "target": "AllTargets",
        "elapsed_s": round(time.time() - t0, 2),
        "stderr": err.strip()[:300],
    }
    assert rc == 0, f"leanchecker-paranoid --fresh failed:\n{out}\n{err}"

    # Export AllTargets to temporary file for kernels 4, 5, 6
    export_path = pathlib.Path(tempfile.gettempdir()) / "lts_epistemic_alltargets.export"
    nanoda_cfg = pathlib.Path(tempfile.gettempdir()) / "lts_epistemic_nanoda.json"
    try:
        print("[export] leanexport AllTargets ...", flush=True)
        t0 = time.time()
        rc, _, err = run_cmd(
            [str(TOOLCHAIN_BIN / "leanexport.exe"), "AllTargets"],
            LEAN_DIR,
            env,
            stdout_path=export_path,
        )
        assert rc == 0 and export_path.stat().st_size > 0, f"leanexport failed: {err}"
        report["leanexport_bytes"] = export_path.stat().st_size
        report["leanexport_elapsed_s"] = round(time.time() - t0, 2)

        # 5. Kernel 4: con-leche --verified
        print("[kernel 4/6] con-leche --verified ...", flush=True)
        t0 = time.time()
        rc, out, err = run_cmd(
            [str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(export_path)], LEAN_DIR, env
        )
        report["kernels"]["4_con_leche_verified"] = {
            "rc": rc,
            "ok": rc == 0,
            "elapsed_s": round(time.time() - t0, 2),
            "stdout": out.strip()[:300],
        }
        assert rc == 0, f"con-leche --verified failed:\n{out}\n{err}"

        # 6. Kernel 5: con-ron --verified
        print("[kernel 5/6] con-ron --verified ...", flush=True)
        t0 = time.time()
        rc, out, err = run_cmd(
            [str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(export_path)], LEAN_DIR, env
        )
        report["kernels"]["5_con_ron_verified"] = {
            "rc": rc,
            "ok": rc == 0,
            "elapsed_s": round(time.time() - t0, 2),
            "stdout": out.strip()[:300],
        }
        assert rc == 0, f"con-ron --verified failed:\n{out}\n{err}"

        # 7. Kernel 6: nanoda_bin
        print("[kernel 6/6] nanoda_bin ...", flush=True)
        t0 = time.time()
        nanoda_cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(export_path),
                    "use_stdin": False,
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "unpermitted_axiom_hard_error": False,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        rc, out, err = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(nanoda_cfg)], LEAN_DIR, env)
        report["kernels"]["6_nanoda_bin"] = {
            "rc": rc,
            "ok": rc == 0,
            "elapsed_s": round(time.time() - t0, 2),
            "stdout": out.strip()[:300],
        }
        assert rc == 0, f"nanoda_bin failed:\n{out}\n{err}"
    finally:
        export_path.unlink(missing_ok=True)
        nanoda_cfg.unlink(missing_ok=True)

    # 8. Three Live Negative Tamper Gates (active Lean 4.35.0 kernel MUST reject all 3!)
    tampers = [
        (
            "tamper_1_false_lem_conv2_peak",
            (
                "import LtsEpistemic.Link4_HypergeometricPeakErratum\n"
                "theorem false_peak : LtsEpistemic.Link4.absLLe 1 4 3 2 := by decide\n"
            ),
        ),
        (
            "tamper_2_false_komlos_depth4_bound",
            (
                "import LtsEpistemic.Link3_KomlosDiscrepancy\n"
                "open LtsEpistemic.Link3.ZSqrt2 in\n"
                "theorem false_kunisky : leZ2 (sub (mul onePlusSqrt2 (pow sqrt2 4)) sqrt2) (mul (ofInt 2) (pow sqrt2 4)) := by decide\n"
            ),
        ),
        (
            "tamper_3_false_review_vote_veto_bypass",
            (
                "import LtsEpistemic.Link5_GovernanceObstruction\n"
                "theorem false_vote : LtsEpistemic.Link5.ltsWillRecord LtsEpistemic.Link5.ltsPolicy703 48 100 1 = true := by decide\n"
            ),
        ),
    ]
    tamper_results = []
    for name, src in tampers:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
            tf.write(src)
            tp = pathlib.Path(tf.name)
        try:
            rc_t, out_t, err_t = run_cmd([str(TOOLCHAIN_BIN / "lean.exe"), str(tp)], LEAN_DIR, env)
            rejected = rc_t != 0
            assert rejected, f"Tamper test {name} unexpectedly succeeded!"
            tamper_results.append(
                {
                    "name": name,
                    "exit_code": rc_t,
                    "rejected_by_kernel": True,
                    "diagnostic_head": (out_t + err_t).strip().splitlines()[0] if (out_t + err_t).strip() else "",
                }
            )
        finally:
            tp.unlink(missing_ok=True)

    report["negative_tamper_gates"] = {"all_rejected": True, "cases": tamper_results}
    report["all_six_kernels_passed"] = all(v["ok"] for v in report["kernels"].values())

    out_json = RESULTS_DIR / "six_kernel_report.json"
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nALL 6 KERNELS + 3 LIVE TAMPER GATES PASSED! Report -> {out_json}", flush=True)


if __name__ == "__main__":
    main()
