#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Exact LeftToSolve Local Proof Verifier (Direct lean.exe -j 1, zero lake.exe RAM overhead):
  1. Runs upstream `tools/lint.py` static security & formatting gate.
  2. Compiles upstream target module (OMAStatements.S_<id> or OMAReductions.R_<id>) directly
     into `.lake/build/lib/lean/` using `lean.exe -j 1` (with `-D autoImplicit=true -D relaxedAutoImplicit=true`,
     matching `tools/check.sh` lines 61-65!).
  3. Compiles submitted proof with exact root-namespace statement guard:
       `example : type_of% @_root_.<decl> := _root_.OMA.solution` (or `¬ (...)` for OMA.disproof)
     plus `#print axioms _root_.OMA.<solution|disproof>`.
  4. Enforces strict axiom hygiene: subset of {propext, Classical.choice, Quot.sound};
     ZERO sorryAx, ZERO Lean.ofReduceBool (native_decide), ZERO custom axioms.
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

WORKSPACE = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO")
FC_DIR = WORKSPACE / ".oma" / "formal-conjectures"
OMA_DIR = WORKSPACE / ".tmp_audit" / "open-math-agents"
ENGINE_DIR = WORKSPACE / "lts-formalization-engine"
RESULTS_DIR = ENGINE_DIR / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

LEAN_EXE = r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def make_lean_env() -> dict[str, str]:
    env = os.environ.copy()
    pkgs = FC_DIR / ".lake" / "packages"
    paths = [str(FC_DIR / ".lake" / "build" / "lib" / "lean")]
    for pkg in ["Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib"]:
        p = pkgs / pkg / ".lake" / "build" / "lib" / "lean"
        if p.exists():
            paths.append(str(p))
    env["LEAN_PATH"] = os.pathsep.join(paths)
    return env


def ssan(pid: str) -> str:
    return "S_" + re.sub(r"[^A-Za-z0-9]", "_", pid)


def rsan(rid: str) -> str:
    return "R_" + re.sub(r"[^A-Za-z0-9]", "_", rid)


def detect_target(proof_path: Path) -> dict:
    pid = proof_path.stem
    src = proof_path.read_text(encoding="utf-8")
    is_disproof = bool(re.search(r"\btheorem\s+OMA\.disproof\b", src))
    thm = "OMA.disproof" if is_disproof else "OMA.solution"
    m_imp = re.search(r"^\s*import\s+([A-Za-z0-9_.]+)", src, re.M)
    mod = m_imp.group(1) if m_imp else f"OMAStatements.{ssan(pid)}"
    if mod.startswith("OMAStatements."):
        decl = f"OMA.{mod.split('.', 1)[1]}.main"
        kind = "statement"
    elif mod.startswith("OMAReductions."):
        m_step = re.match(r"^(.+\.R\d+)\.H([1-4])$", pid)
        assert m_step, f"Invalid step id {pid}"
        decl = f"OMA.{rsan(m_step.group(1))}.H{m_step.group(2)}"
        kind = "step"
    else:
        m_type = re.search(r"type_of%\s+@([A-Za-z0-9_.']+)", src)
        assert m_type, f"Could not parse type_of% target in {proof_path}"
        decl = m_type.group(1)
        kind = "catalog"
    return {"id": pid, "module": mod, "decl": decl, "theorem": thm, "disproof": is_disproof, "kind": kind}


def run_upstream_lint(proof_path: Path, info: dict) -> dict:
    pid = info["id"]
    with tempfile.TemporaryDirectory(prefix="oma_lint_") as tmp:
        tdir = Path(tmp)
        (tdir / "proofs").mkdir()
        (tdir / "data").mkdir()
        shutil.copy2(proof_path, tdir / "proofs" / proof_path.name)
        shutil.copy2(OMA_DIR / "data" / "catalog.json", tdir / "data" / "catalog.json")
        oma_cache = WORKSPACE / ".oma"
        for fn in ["extra.json", "extra2.json", "extra3.json.gz"]:
            cached = oma_cache / fn
            if not cached.exists():
                raw = subprocess.check_output(
                    ["git", "-c", "http.sslBackend=openssl", "-C", str(OMA_DIR), "show", f"HEAD:data/{fn}"]
                )
                cached.write_bytes(raw)
            shutil.copy2(cached, tdir / "data" / fn)
        if info["kind"] == "statement":
            (tdir / "statements").mkdir()
            src_st = FC_DIR / "OMAStatements" / f"{ssan(pid)}.lean"
            shutil.copy2(src_st, tdir / "statements" / f"{pid}.lean")
        elif info["kind"] == "step":
            (tdir / "reductions").mkdir()
            rid = re.sub(r"\.H[1-4]$", "", pid)
            src_red = FC_DIR / "OMAReductions" / f"{rsan(rid)}.lean"
            shutil.copy2(src_red, tdir / "reductions" / f"{rid}.lean")
            # Also copy statement prerequisite if the reduction imports OMAStatements.*
            red_txt = src_red.read_text(encoding="utf-8", errors="ignore")
            m_st = re.search(r"import\s+OMAStatements\.(S_[A-Za-z0-9_]+)", red_txt)
            if m_st:
                parent_id = re.sub(r"\.R\d+$", "", rid)
                (tdir / "statements").mkdir(exist_ok=True)
                st_file = FC_DIR / "OMAStatements" / f"{m_st.group(1)}.lean"
                if st_file.exists():
                    shutil.copy2(st_file, tdir / "statements" / f"{parent_id}.lean")
        p = subprocess.run(
            [sys.executable, "-I", str(OMA_DIR / "tools" / "lint.py"), f"proofs/{proof_path.name}", "data/catalog.json"],
            cwd=str(tdir), capture_output=True, text=True, timeout=60,
        )
        try:
            res = json.loads(p.stdout)
        except Exception:
            res = {"ok": False, "errors": [p.stdout + p.stderr]}
        res["rc"] = p.returncode
        return res


def compile_module_direct(mod: str, env: dict[str, str]) -> tuple[int, str, float]:
    rel_parts = mod.split(".")
    src_file = FC_DIR.joinpath(*rel_parts).with_suffix(".lean")
    olean_file = (FC_DIR / ".lake" / "build" / "lib" / "lean").joinpath(*rel_parts).with_suffix(".olean")
    if olean_file.exists() and olean_file.stat().st_mtime >= src_file.stat().st_mtime:
        return 0, "cached", 0.0
    olean_file.parent.mkdir(parents=True, exist_ok=True)
    # If this is a reduction importing an OMAStatements module, compile that prerequisite first!
    txt = src_file.read_text(encoding="utf-8", errors="ignore")
    for dep in re.findall(r"^\s*import\s+((?:OMAStatements|OMAReductions)\.[A-Za-z0-9_.]+)", txt, re.M):
        rc_d, msg_d, _ = compile_module_direct(dep, env)
        if rc_d != 0:
            return rc_d, f"dep {dep} failed: {msg_d}", 0.0
    for attempt in range(1, 21):
        t0 = time.perf_counter()
        p = subprocess.run(
            [
                LEAN_EXE, "-j", "1",
                "-R", str(FC_DIR),
                "-D", "autoImplicit=true",
                "-D", "relaxedAutoImplicit=true",
                "-o", str(olean_file),
                str(src_file),
            ],
            cwd=str(FC_DIR), env=env, capture_output=True, text=True, timeout=240,
        )
        dt = round(time.perf_counter() - t0, 2)
        msg = (p.stdout + "\n" + p.stderr).strip()
        if p.returncode == 0 or ("failed to read file" not in msg and "bad_alloc" not in msg and "out of memory" not in msg):
            return p.returncode, msg, dt
        print(f"    [retry {attempt}/20] transient VM commit pressure on {mod}; waiting 6s...", flush=True)
        time.sleep(6)
    return p.returncode, msg, dt


def verify_one(proof_path: Path, env: dict[str, str]) -> dict:
    info = detect_target(proof_path)
    pid = info["id"]
    print(f"\n=== [{pid}] Verifying ({info['kind']}, mod={info['module']}) ===", flush=True)

    # 1. Upstream tools/lint.py check
    lint_res = run_upstream_lint(proof_path, info)
    print(f"  [lint.py] ok={lint_res.get('ok')} errors={lint_res.get('errors')}", flush=True)

    # 2. Direct lean.exe -j 1 build of upstream module
    rc_mod, mod_msg, dt_mod = compile_module_direct(info["module"], env)
    print(f"  [lean module {info['module']}] rc={rc_mod} ({dt_mod}s) {'(cached)' if mod_msg == 'cached' else ''}", flush=True)
    if rc_mod != 0:
        print("  MOD ERR:", mod_msg[-600:], flush=True)
        return {"id": pid, "passed": False, "stage": "module_build", "lint_ok": bool(lint_res.get("ok")), "diagnostic": mod_msg[-800:]}

    # 3. Direct lean.exe -j 1 verification with root-namespace statement guard + #print axioms
    src = proof_path.read_text(encoding="utf-8")
    decl = info["decl"]
    thm = info["theorem"]
    if info["kind"] == "step":
        guard = f"example : ¬ (_root_.{decl}) := _root_.{thm}" if info["disproof"] else f"example : _root_.{decl} := _root_.{thm}"
    else:
        guard = f"example : ¬ (type_of% @_root_.{decl}) := _root_.{thm}" if info["disproof"] else f"example : type_of% @_root_.{decl} := _root_.{thm}"
    check_code = (
        src.rstrip()
        + "\n\n-- Exact root-namespace statement guard & axiom audit\n"
        + guard + "\n"
        + f"#print axioms _root_.{thm}\n"
    )
    tmp_lean = FC_DIR / f"_Check_{ssan(pid)}.lean"
    tmp_lean.write_text(check_code, encoding="utf-8")
    dt_proof = 0.0
    combined = ""
    p_lean = None
    try:
        for attempt in range(1, 21):
            t2 = time.perf_counter()
            p_lean = subprocess.run(
                [LEAN_EXE, "-j", "1", "-R", str(FC_DIR), str(tmp_lean)],
                cwd=str(FC_DIR), env=env, capture_output=True, text=True, timeout=240,
            )
            dt_proof = round(time.perf_counter() - t2, 2)
            combined = (p_lean.stdout + "\n" + p_lean.stderr).strip()
            if p_lean.returncode == 0 or ("failed to read file" not in combined and "bad_alloc" not in combined and "out of memory" not in combined):
                break
            print(f"    [retry {attempt}/20] transient VM commit pressure on {pid}; waiting 6s...", flush=True)
            time.sleep(6)
    finally:
        if tmp_lean.exists():
            tmp_lean.unlink()
    axioms_line = ""
    axioms: list[str] = []
    m1 = re.search(r"'[^']+' does not depend on any axioms", combined)
    m2 = re.search(r"'[^']+' depends on axioms:\s*\[([^\]]*)\]", combined, re.S)
    if m1:
        axioms_line = m1.group(0)
        axioms = []
    elif m2:
        axioms_line = " ".join(m2.group(0).split())
        axioms = [a.strip() for a in m2.group(1).split(",") if a.strip()]

    axioms_ok = (p_lean.returncode == 0) and bool(axioms_line) and set(axioms).issubset(ALLOWED_AXIOMS)
    lint_ok = bool(lint_res.get("ok"))
    passed = (p_lean.returncode == 0) and axioms_ok and lint_ok
    print(f"  [lean verify] rc={p_lean.returncode} ({dt_proof}s) | {axioms_line or 'NO AXIOM LINE'} | PASS={passed}", flush=True)
    if not passed:
        err_lines = [ln for ln in combined.splitlines() if "error:" in ln or "failed" in ln or "type mismatch" in ln or "unknown" in ln]
        print("  DIAGNOSTIC (top):", combined[:1800], flush=True)
        if err_lines:
            print("  ERROR LINES:\n    " + "\n    ".join(err_lines[:12]), flush=True)
    return {
        "id": pid,
        "kind": info["kind"],
        "polarity": "disproof" if info["disproof"] else "proof",
        "file": str(proof_path),
        "module": info["module"],
        "decl": decl,
        "lint_ok": lint_ok,
        "lint_errors": lint_res.get("errors", []),
        "compiles": p_lean.returncode == 0,
        "guard_ok": p_lean.returncode == 0,
        "axioms": axioms,
        "axioms_line": axioms_line,
        "axioms_ok": axioms_ok,
        "module_seconds": dt_mod,
        "proof_seconds": dt_proof,
        "passed": passed,
        "diagnostic": "" if passed else combined[-1000:],
    }


def main() -> int:
    env = make_lean_env()
    files = [Path(a) for a in sys.argv[1:]] if len(sys.argv) > 1 else sorted((ENGINE_DIR / "proofs").glob("*.lean"))
    results_file = RESULTS_DIR / "verified_proofs.json"
    existing = {}
    if results_file.exists():
        for row in json.loads(results_file.read_text(encoding="utf-8")):
            existing[row["id"]] = row

    all_ok = True
    for f in files:
        res = verify_one(f, env)
        existing[res["id"]] = res
        if not res["passed"]:
            all_ok = False
        results_file.write_text(json.dumps(list(existing.values()), indent=2) + "\n", encoding="utf-8")

    passed_cnt = sum(1 for r in existing.values() if r["passed"])
    print(f"\n=== SUMMARY: {passed_cnt}/{len(existing)} PROOFS VERIFIED PASS ===", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
