# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Multi-Kernel Independent Lean 4.35.0 Verification & Live Negative Tamper Gate.

Runs ALL SIX independent Lean 4.35.0 type-checking kernels on `PalomarSolution`
(transitively importing the entire zero-Mathlib `AutoImplicitCovering` core):
  1. `lean` / `lake build --wfail` (reference C++ kernel)
  2. `leanchecker --fresh` (fresh-environment C++ kernel)
  3. `leanchecker-paranoid --fresh` (paranoid C++ kernel)
  4. `con-leche --verified` (independent Rust kernel on `leanexport`)
  5. `con-ron --verified` (independent Rust kernel on `leanexport`)
  6. `nanoda_bin` (independent Rust kernel on `leanexport`)

Enforces ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `native_decide`, ZERO custom axioms
across ALL exported theorems, plus statement-fidelity locking and a live negative tamper gate.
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

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

ELAN_BIN = Path.home() / ".elan" / "bin"
TC_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{ELAN_BIN};{TC_BIN};" + env.get("PATH", "")
    return env


def run_cmd(
    args: list[str], cwd: Path, env: dict[str, str], stdout_file: Path | None = None
) -> tuple[int, float, str, str]:
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(args, cwd=str(cwd), env=env, stdout=fh, stderr=subprocess.PIPE)
        return (
            p.returncode,
            round(time.time() - t0, 3),
            f"<written to {stdout_file.name}>",
            p.stderr.decode("utf-8", errors="replace"),
        )
    p = subprocess.run(
        args,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return p.returncode, round(time.time() - t0, 3), p.stdout, p.stderr


def strip_lean_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    in_line = False
    in_guill = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                i += 1
        elif in_guill:
            if c == "»":
                in_guill = False
            i += 1
        else:
            if c == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                in_line = True
                i += 2
            elif c == '"':
                in_str = True
                i += 1
            elif c == "'" and i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n":
                if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                    i += 4
                elif src[i + 2] == "'":
                    i += 3
                else:
                    out.append(c)
                    i += 1
            elif c == "«":
                in_guill = True
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def main() -> None:
    env = make_env()
    report: dict = {"toolchain": "leanprover/lean4:v4.35.0", "kernels": {}, "gates": {}}
    failed = False

    # Gate 0: Static forbidden-token scan across all non-Challenge proof files
    forbidden_patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("decide_plus_native", re.compile(r"\bdecide\s*\+\s*native\b")),
        ("axiom_decl", re.compile(r"^\s*(?:private\s+|public\s+)?axiom\b", re.M)),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("partial", re.compile(r"^\s*(?:private\s+|public\s+)?partial\b", re.M)),
        ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
        ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ]
    static_hits: list[str] = []
    scanned_files: list[str] = []
    for lf in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in lf.parts or lf.name in ("Challenge.lean", "PalomarChallenge.lean", "VerifyAxioms.lean"):
            continue
        rel = str(lf.relative_to(LEAN_DIR)).replace("\\", "/")
        scanned_files.append(rel)
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        for pname, rx in forbidden_patterns:
            if rx.search(stripped):
                static_hits.append(f"{rel}:{pname}")
    ok_static = len(static_hits) == 0 and len(scanned_files) >= 9
    report["gates"]["static_forbidden_token_scan"] = {
        "pass": ok_static,
        "scanned_files": scanned_files,
        "hits": static_hits,
    }
    print(f"[Gate 0] Static forbidden-token scan: pass={ok_static} ({len(scanned_files)} files, hits={static_hits})", flush=True)
    if not ok_static:
        failed = True

    # Kernel 1: lake build --wfail
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "build", "--wfail"], LEAN_DIR, env)
    report["kernels"]["lean_reference_wfail"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt}
    print(f"[Kernel 1] lean (lake build --wfail): pass={rc == 0} ({dt}s)", flush=True)
    if rc != 0:
        print(out[-800:], err[-800:])
        failed = True

    # Gate 1: VerifyAxioms audit — ZERO Classical.choice, ZERO sorryAx, ZERO native_decide across ALL theorems
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", "VerifyAxioms.lean"], LEAN_DIR, env)
    axioms_text = (out + err).replace("\r\n", "\n")
    (RESULTS_DIR / "lean_axioms.txt").write_bytes(axioms_text.encode("utf-8"))
    (LEAN_DIR / "AXIOMS_VERBATIM.txt").write_bytes(axioms_text.encode("utf-8"))
    banned = ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Classical.choice"]
    banned_hits = [b for b in banned if b in axioms_text]
    entries: list[str] = []
    for ln in axioms_text.splitlines():
        if ln.startswith("'"):
            entries.append(ln.strip())
        elif entries and ln.strip():
            entries[-1] += " " + ln.strip()
    allowed_axioms = {"propext", "Quot.sound"}
    zero_axiom_count = 0
    zero_cc_count = 0
    for entry in entries:
        if "does not depend on any axioms" in entry:
            zero_axiom_count += 1
            zero_cc_count += 1
        elif "depends on axioms:" in entry:
            m_ax = re.search(r"\[([^\]]*)\]", entry)
            if m_ax:
                used = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
                unknown = used - allowed_axioms
                if unknown:
                    banned_hits.append(f"disallowed_axiom:{unknown}")
                else:
                    zero_cc_count += 1
    ok_ax = rc == 0 and len(banned_hits) == 0 and len(entries) >= 45
    report["gates"]["verify_axioms"] = {
        "pass": ok_ax,
        "rc": rc,
        "elapsed_s": dt,
        "audited_theorems": len(entries),
        "zero_axiom_theorems": zero_axiom_count,
        "zero_classical_choice_theorems": zero_cc_count,
        "banned_hits": banned_hits,
    }
    print(
        f"[Gate 1] VerifyAxioms: pass={ok_ax} ({len(entries)} theorems, "
        f"{zero_axiom_count} zero-axiom, {zero_cc_count} zero-Classical.choice, banned={banned_hits}, {dt}s)",
        flush=True,
    )
    if not ok_ax:
        print(axioms_text[:1200])
        failed = True

    # Gate 2: Statement-fidelity signature matching
    sig_re = re.compile(r"^\s*(?:public\s+)?theorem\s+([A-Za-z0-9_]+)((?:(?!:=).)*?)\s*:=", re.S | re.M)

    def extract_sigs(path: Path) -> dict[str, str]:
        txt = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        return {m.group(1): " ".join(m.group(2).split()) for m in sig_re.finditer(txt)}

    pc_sigs = extract_sigs(LEAN_DIR / "PalomarChallenge.lean")
    ps_sigs = extract_sigs(LEAN_DIR / "PalomarSolution.lean")
    c_sigs = extract_sigs(LEAN_DIR / "Challenge.lean")
    s_sigs = extract_sigs(LEAN_DIR / "Solution.lean")
    ok_palomar = pc_sigs == ps_sigs and len(pc_sigs) == 5
    ok_chal = c_sigs == s_sigs and len(c_sigs) == 5
    report["gates"]["statement_fidelity"] = {
        "pass": ok_palomar and ok_chal,
        "palomar_match": ok_palomar,
        "palomar_count": len(pc_sigs),
        "palomar_theorems": sorted(pc_sigs.keys()),
        "challenge_match": ok_chal,
        "challenge_count": len(c_sigs),
        "challenge_theorems": sorted(c_sigs.keys()),
    }
    print(
        f"[Gate 2] Statement fidelity: pass={ok_palomar and ok_chal} "
        f"(Palomar={len(pc_sigs)}, Challenge={len(c_sigs)})",
        flush=True,
    )
    if not (ok_palomar and ok_chal):
        failed = True

    # Kernel 2: leanchecker --fresh
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "leanchecker", "--fresh", "PalomarSolution"], LEAN_DIR, env)
    report["kernels"]["leanchecker_fresh"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stderr": err.strip()[:400]}
    print(f"[Kernel 2] leanchecker --fresh: pass={rc == 0} ({dt}s)", flush=True)
    if rc != 0:
        print(err[-400:])
        failed = True

    # Kernel 3: leanchecker-paranoid --fresh
    rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "leanchecker-paranoid", "--fresh", "PalomarSolution"], LEAN_DIR, env)
    report["kernels"]["leanchecker_paranoid_fresh"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stderr": err.strip()[:400]}
    print(f"[Kernel 3] leanchecker-paranoid --fresh: pass={rc == 0} ({dt}s)", flush=True)
    if rc != 0:
        print(err[-400:])
        failed = True

    # Export via leanexport
    export_path = RESULTS_DIR / "palomar_solution.export"
    rc, dt, out, err = run_cmd(
        [str(TC_BIN / "lake.exe"), "env", "leanexport", "PalomarSolution"],
        LEAN_DIR,
        env,
        stdout_file=export_path,
    )
    exp_ok = rc == 0 and export_path.exists() and export_path.stat().st_size > 1000
    exp_sha = hashlib.sha256(export_path.read_bytes()).hexdigest() if exp_ok else ""
    report["gates"]["leanexport"] = {
        "pass": exp_ok,
        "rc": rc,
        "elapsed_s": dt,
        "bytes": export_path.stat().st_size if export_path.exists() else 0,
        "sha256": exp_sha,
        "stderr": err.strip()[:400],
    }
    print(f"[Export] leanexport: pass={exp_ok} ({report['gates']['leanexport']['bytes']:,} bytes, {dt}s)", flush=True)
    if not exp_ok:
        failed = True

    if exp_ok:
        # Kernel 4: con-leche --verified
        rc, dt, out, err = run_cmd([str(TC_BIN / "con-leche.exe"), "--verified", str(export_path)], LEAN_DIR, env)
        report["kernels"]["con_leche_verified"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stdout": out.strip()[:300], "stderr": err.strip()[:300]}
        print(f"[Kernel 4] con-leche --verified: pass={rc == 0} ({dt}s) {out.strip()[:100]}", flush=True)
        if rc != 0:
            failed = True

        # Kernel 5: con-ron --verified
        rc, dt, out, err = run_cmd([str(TC_BIN / "con-ron.exe"), "--verified", str(export_path)], LEAN_DIR, env)
        report["kernels"]["con_ron_verified"] = {"pass": rc == 0, "rc": rc, "elapsed_s": dt, "stdout": out.strip()[:300], "stderr": err.strip()[:300]}
        print(f"[Kernel 5] con-ron --verified: pass={rc == 0} ({dt}s) {out.strip()[:100]}", flush=True)
        if rc != 0:
            failed = True

        # Kernel 6: nanoda_bin
        nanoda_cfg = RESULTS_DIR / "nanoda_config.json"
        nanoda_cfg.write_bytes(
            (json.dumps(
                {
                    "export_file_path": str(export_path),
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "use_stdin": False,
                    "unpermitted_axiom_hard_error": False,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                },
                indent=2,
            )
            + "\n").encode("utf-8")
        )
        rc, dt, out, err = run_cmd([str(TC_BIN / "nanoda_bin.exe"), str(nanoda_cfg)], LEAN_DIR, env)
        report["kernels"]["nanoda_bin"] = {
            "pass": rc == 0,
            "rc": rc,
            "elapsed_s": dt,
            "stdout": out.strip()[:300],
            "stderr": err.strip()[:300],
        }
        print(f"[Kernel 6] nanoda_bin: pass={rc == 0} ({dt}s) {out.strip()[:100]}", flush=True)
        if rc != 0:
            failed = True

    # Gate 3: Live Negative Tamper Gate (prove Lean kernel REJECTS a false theorem!)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(LEAN_DIR), delete=False, encoding="utf-8") as tf:
        tf.write("import AutoImplicitCovering.Erdos689PrimeCovering\n")
        tf.write("open AutoImplicitCovering.Erdos689PrimeCovering\n")
        tf.write("theorem tamper_false_erdos689 : bareCapacity 137 = 275 := by decide\n")
        tamper_path = Path(tf.name)
    try:
        rc, dt, out, err = run_cmd([str(TC_BIN / "lake.exe"), "env", "lean", str(tamper_path)], LEAN_DIR, env)
        tamper_ok = rc != 0
        report["gates"]["live_negative_tamper"] = {
            "pass": tamper_ok,
            "rejected_rc": rc,
            "elapsed_s": dt,
            "diagnostic": (out + err).strip()[:300],
        }
        print(f"[Gate 3] Live negative tamper (kernel rejects false claim): pass={tamper_ok} (rc={rc}, {dt}s)", flush=True)
        if not tamper_ok:
            failed = True
    finally:
        tamper_path.unlink(missing_ok=True)

    # Remove export file after hashing so repo stays well under 5 MB Build Standard cap
    if export_path.exists():
        export_path.unlink()
        report["gates"]["leanexport"]["cleaned_after_verification"] = True

    thm_count = 0
    file_counts = {}
    for lf in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in lf.parts or lf.name in ("Challenge.lean", "PalomarChallenge.lean", "VerifyAxioms.lean"):
            continue
        txt = lf.read_text(encoding="utf-8")
        c = len(re.findall(r"^\s*(?:private\s+|public\s+)?(?:theorem|lemma)\s+", txt, re.M))
        file_counts[str(lf.relative_to(LEAN_DIR)).replace("\\", "/")] = c
        thm_count += c
    report["stats"] = {
        "total_zero_mathlib_theorems": thm_count,
        "by_file": file_counts,
        "six_kernels_all_pass": all(
            report["kernels"].get(k, {}).get("pass", False)
            for k in [
                "lean_reference_wfail",
                "leanchecker_fresh",
                "leanchecker_paranoid_fresh",
                "con_leche_verified",
                "con_ron_verified",
                "nanoda_bin",
            ]
        ),
    }
    report["overall_pass"] = not failed

    out_json = RESULTS_DIR / "six_kernel_report.json"
    out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"\nWrote {out_json} (overall_pass={report['overall_pass']}, theorems={thm_count})", flush=True)
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
