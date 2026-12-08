#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Parallel local exact mirror of lefttosolve2/open-math-agents tools/check.sh.

For each proofs/<id>.lean:
  1. Runs upstream `tools/lint.py proofs/<id>.lean data/catalog.json`
  2. Compiles `OMAStatements/S_<sanitized>.lean` (with -DautoImplicit=true -DrelaxedAutoImplicit=true
     matching upstream check.sh) into local lock-free olean cache `build/oleans/`
  3. Appends the exact upstream root-namespace statement guard + `#print axioms _root_.<thm>`
     to a temporary check file (never modifying the submitted proofs/<id>.lean)
  4. Runs Lean 4.33.1 (`lean.exe`) across parallel workers and checks:
       - rc == 0, 0 compiler errors
       - axioms strictly subset of {propext, Classical.choice, Quot.sound}
       - zero sorryAx, Lean.ofReduceBool, Lean.trustCompiler
"""
from __future__ import annotations

import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

BATCH = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\oma-batch")
FC_ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\formal-conjectures")
TC_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.33.1\bin")
LEAN_EXE = TC_BIN / "lean.exe"
STAGE_ROOT = BATCH / "build" / "stage"
OLEAN_ROOT = BATCH / "build" / "oleans"
TMP_ROOT = BATCH / "build" / "tmp_checks"


def build_lean_path() -> str:
    paths = [str(OLEAN_ROOT)]
    main_lib = FC_ROOT / ".lake" / "build" / "lib" / "lean"
    if main_lib.exists():
        paths.append(str(main_lib))
    pkgs_dir = FC_ROOT / ".lake" / "packages"
    if pkgs_dir.exists():
        for pkg in sorted(pkgs_dir.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.exists():
                paths.append(str(lib))
    return ";".join(paths)


def san_stmt(pid: str) -> str:
    return "S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)


def make_env() -> dict[str, str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path()
    env["PATH"] = f"{TC_BIN};" + env.get("PATH", "")
    return env


def ensure_stmt_olean(pid: str, env: dict[str, str]) -> tuple[bool, str]:
    mod_base = san_stmt(pid)
    src_orig = BATCH / "statements" / f"{pid}.lean"
    if not src_orig.exists():
        return False, f"missing statements/{pid}.lean"
    stage_dir = STAGE_ROOT / "OMAStatements"
    olean_dir = OLEAN_ROOT / "OMAStatements"
    stage_dir.mkdir(parents=True, exist_ok=True)
    olean_dir.mkdir(parents=True, exist_ok=True)
    staged = stage_dir / f"{mod_base}.lean"
    out_olean = olean_dir / f"{mod_base}.olean"
    raw = src_orig.read_bytes()
    if (not staged.exists()) or staged.read_bytes() != raw:
        staged.write_bytes(raw)
        if out_olean.exists():
            out_olean.unlink()
    if out_olean.exists():
        return True, "cached"
    last_err = ""
    for attempt in range(4):
        p = subprocess.run(
            [
                str(LEAN_EXE),
                "-j",
                "1",
                "-DautoImplicit=true",
                "-DrelaxedAutoImplicit=true",
                "-R",
                str(STAGE_ROOT),
                "-o",
                str(out_olean),
                str(staged),
            ],
            cwd=str(STAGE_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=240,
        )
        if p.returncode == 0 and out_olean.exists():
            return True, "built"
        last_err = (p.stdout + "\n" + p.stderr).strip()
        if ("failed to read file" in last_err or "os error" in last_err) and attempt < 3:
            time.sleep(2 + attempt * 2)
            continue
        break
    return False, last_err[:1200]


def verify_one(pid: str) -> dict:
    t0 = time.time()
    env = make_env()
    rel_proof = f"proofs/{pid}.lean"
    proof_path = BATCH / "proofs" / f"{pid}.lean"
    if not proof_path.exists():
        return {"id": pid, "pass": False, "stage": "missing_proof", "error": f"missing {rel_proof}"}

    # 1. Upstream tools/lint.py (with --id-cache and retry)
    id_cache = BATCH / "build" / "lint_ids.cache"
    id_cache.parent.mkdir(parents=True, exist_ok=True)
    lint_json = {"ok": False, "errors": ["lint failed"]}
    lp_rc = 1
    for attempt in range(3):
        lp = subprocess.run(
            [
                sys.executable, "-I",
                str(BATCH / "tools" / "lint.py"),
                rel_proof,
                str(BATCH / "data" / "catalog.json"),
                "--id-cache",
                str(id_cache),
            ],
            cwd=str(BATCH),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
        lp_rc = lp.returncode
        if lp.stdout.strip():
            try:
                lint_json = json.loads(lp.stdout.strip())
                break
            except Exception:
                lint_json = {"ok": False, "errors": [lp.stdout + "\n" + lp.stderr]}
        time.sleep(0.5)
    if lp_rc != 0 or not lint_json.get("ok"):
        return {"id": pid, "pass": False, "stage": "lint", "lint": lint_json, "elapsed_s": round(time.time() - t0, 2)}

    # 2. Ensure OMAStatements olean if needed
    imp = lint_json.get("imports", "")
    if imp.startswith("OMAStatements."):
        ok_s, msg_s = ensure_stmt_olean(pid, env)
        if not ok_s:
            return {"id": pid, "pass": False, "stage": "stmt_compile", "error": msg_s, "elapsed_s": round(time.time() - t0, 2)}

    # 3. Build exact upstream guard + #print axioms wrapper
    t = lint_json.get("target") or ""
    th = lint_json.get("theorem") or ""
    root_t = ("type_of% @_root_." + t[len("type_of% @"):]) if t.startswith("type_of% @") else ("_root_." + t)
    if th.endswith(".disproof"):
        guard = f"example : ¬ ({root_t}) := _root_.{th}"
    else:
        guard = f"example : {root_t} := _root_.{th}"

    TMP_ROOT.mkdir(parents=True, exist_ok=True)
    tmp_file = TMP_ROOT / f"check_{re.sub(r'[^A-Za-z0-9]', '_', pid)}.lean"
    src = proof_path.read_text(encoding="utf-8")
    tmp_file.write_text(f"{src}\n\n{guard}\n#print axioms _root_.{th}\n", encoding="utf-8", newline="\n")

    # 4. Run Lean 4.33.1 (-j 1 with transient mmap retry)
    combined = ""
    cp_rc = 1
    for attempt in range(4):
        cp = subprocess.run(
            [str(LEAN_EXE), "-j", "1", str(tmp_file)],
            cwd=str(BATCH),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=300,
        )
        cp_rc = cp.returncode
        combined = (cp.stdout + "\n" + cp.stderr).strip()
        if cp_rc == 0:
            break
        if ("failed to read file" in combined or "os error" in combined) and attempt < 3:
            time.sleep(2 + attempt * 2)
            continue
        break
    m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", combined, re.S)
    axioms = [a.strip() for a in m_ax.group(1).split(",") if a.strip()] if m_ax else []
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    bad_ax = [a for a in axioms if a not in allowed]
    no_ax_line = "does not depend on any axioms" in combined
    ax_ok = (no_ax_line or bool(m_ax)) and len(bad_ax) == 0 and ("sorryAx" not in combined)
    ok = cp_rc == 0 and ax_ok and (": error" not in combined)
    return {
        "id": pid,
        "pass": ok,
        "stage": "ok" if ok else "lean_check",
        "polarity": lint_json.get("polarity"),
        "theorem": th,
        "axioms": axioms,
        "bad_axioms": bad_ax,
        "elapsed_s": round(time.time() - t0, 2),
        "output": combined[:1800],
    }


def main() -> None:
    if len(sys.argv) > 1:
        pids = [a.removeprefix("proofs/").removesuffix(".lean") for a in sys.argv[1:]]
    else:
        pids = sorted(p.stem for p in (BATCH / "proofs").glob("*.lean"))
    workers = 1
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(verify_one, pids):
            results.append(res)
            tag = "PASS" if res["pass"] else "FAIL"
            print(f"[{tag}] {res['id']} ({res.get('polarity','?')}, {res.get('elapsed_s',0)}s) axioms={res.get('axioms',[])}", flush=True)
            if not res["pass"]:
                print("   ", (res.get("output") or res.get("error") or str(res.get("lint")))[:900], flush=True)
    rep = {
        "total": len(results),
        "passed": sum(1 for r in results if r["pass"]),
        "failed": sum(1 for r in results if not r["pass"]),
        "results": results,
    }
    (BATCH / "batch_verify_report.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"SUMMARY: {rep['passed']}/{rep['total']} PASSED")
    if rep["failed"] > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
