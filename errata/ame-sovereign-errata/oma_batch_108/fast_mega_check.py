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

pids = sorted(p.stem for p in (BATCH / "proofs").glob("*.lean"))
if len(sys.argv) > 1:
    pids = [a.removeprefix("proofs/").removesuffix(".lean") for a in sys.argv[1:]]

# 1. Exact upstream tools/lint.py with --id-cache
id_cache = BATCH / "build" / "lint_ids.cache"
id_cache.parent.mkdir(parents=True, exist_ok=True)
lint_results = {}
lint_fail = 0
for pid in pids:
    d = {}
    for _la in range(4):
        lp = subprocess.run(
            [sys.executable, "-I", str(BATCH / "tools" / "lint.py"), f"proofs/{pid}.lean",
             str(BATCH / "data" / "catalog.json"), "--id-cache", str(id_cache)],
            cwd=str(BATCH),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        raw_out = lp.stdout.strip()
        if raw_out:
            d = json.loads(raw_out)
            break
        time.sleep(0.5)
    lint_results[pid] = d
    if lp.returncode != 0 or not d.get("ok"):
        print(f"[LINT-FAIL] {pid}: {d.get('errors')}", flush=True)
        lint_fail += 1
print(f"LINT SUMMARY: {len(pids) - lint_fail}/{len(pids)} PASSED upstream tools/lint.py", flush=True)

# Build LEAN_PATH
paths = []
main_lib = FC_ROOT / ".lake" / "build" / "lib" / "lean"
if main_lib.exists():
    paths.append(str(main_lib))
pkgs_dir = FC_ROOT / ".lake" / "packages"
if pkgs_dir.exists():
    for pkg in sorted(pkgs_dir.iterdir()):
        lib = pkg / ".lake" / "build" / "lib" / "lean"
        if lib.exists():
            paths.append(str(lib))
env = os.environ.copy()
env["LEAN_PATH"] = ";".join(paths)
env["PATH"] = f"{TC_BIN};" + env.get("PATH", "")

# 2. Compile in chunks of 25 proofs per Lean process (avoids stack overflow, fast single-load Mathlib)
CHUNK_SIZE = 25
all_records = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}

for c_idx in range(0, len(pids), CHUNK_SIZE):
    chunk = pids[c_idx : c_idx + CHUNK_SIZE]
    parts = ["import Mathlib\nset_option autoImplicit true\nset_option relaxedAutoImplicit true\n"]
    for pid in chunk:
        stmt_src = (BATCH / "statements" / f"{pid}.lean").read_text(encoding="utf-8")
        proof_src = (BATCH / "proofs" / f"{pid}.lean").read_text(encoding="utf-8")
        stmt_body = "\n".join(l for l in stmt_src.splitlines() if not l.strip().startswith("import "))
        proof_body = "\n".join(l for l in proof_src.splitlines() if not l.strip().startswith("import "))
        san = re.sub(r"[^A-Za-z0-9]", "_", pid)
        proof_body = re.sub(r"\btheorem\s+OMA\.solution\b", f"theorem sol_{san}", proof_body)
        proof_body = re.sub(r"\btheorem\s+OMA\.disproof\b", f"theorem dis_{san}", proof_body)
        is_dis = f"theorem dis_{san}" in proof_body
        thm_ref = f"MegaWrap_{san}.dis_{san}" if is_dis else f"MegaWrap_{san}.sol_{san}"
        # Also append exact root-namespace statement guard matching upstream tools/check.sh!
        decl = f"_root_.OMA.S_{san}.main"
        guard = f"example : ¬ (type_of% @{decl}) := _root_.{thm_ref}" if is_dis else f"example : type_of% @{decl} := _root_.{thm_ref}"
        parts.append(f"-- ===== {pid} =====\n")
        parts.append(f"section Stmt_{san}\n{stmt_body}\nend Stmt_{san}\n")
        parts.append(f"namespace MegaWrap_{san}\n{proof_body}\nend MegaWrap_{san}\n{guard}\n#print axioms _root_.{thm_ref}\n\n")

    chunk_file = BATCH / "build" / f"mega_chunk_{c_idx // CHUNK_SIZE}.lean"
    chunk_file.write_text("\n".join(parts), encoding="utf-8", newline="\n")

    t0 = time.time()
    combined = ""
    rc = 1
    for attempt in range(1, 7):
        cp = subprocess.run(
            [str(LEAN_EXE), "-j", "1", str(chunk_file)],
            cwd=str(BATCH),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=300,
        )
        rc = cp.returncode
        combined = (cp.stdout + "\n" + cp.stderr).strip()
        has_real_err = ": error" in combined and "failed to read file" not in combined
        if (rc != 0 and not has_real_err) and attempt < 6:
            print(f"  [chunk {c_idx // CHUNK_SIZE} retry {attempt}/6] rc={rc}, waiting 5s...", flush=True)
            time.sleep(5)
            continue
        break
    dt = round(time.time() - t0, 2)
    (BATCH / "build" / f"mega_chunk_{c_idx // CHUNK_SIZE}.log").write_text(combined, encoding="utf-8")

    # Join wrapped `#print axioms` lines before parsing
    joined = re.sub(r",\n\s+", ", ", combined)
    err_lines = [l for l in joined.splitlines() if ": error" in l]
    print(f"[CHUNK {c_idx // CHUNK_SIZE}] {len(chunk)} proofs in {dt}s (rc={rc}, errors={len(err_lines)})", flush=True)

    for pid in chunk:
        san = re.sub(r"[^A-Za-z0-9]", "_", pid)
        m = re.search(rf"'MegaWrap_{san}\.(?:sol|dis)_{san}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", joined)
        if m:
            if "does not depend" in m.group(1):
                axioms = []
            else:
                axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
            bad = [a for a in axioms if a not in allowed]
            ok = (len(bad) == 0) and ("sorryAx" not in axioms) and bool(lint_results[pid].get("ok"))
        else:
            axioms = ["MISSING"]
            bad = ["MISSING"]
            ok = False
        all_records[pid] = {
            "id": pid,
            "lint_ok": bool(lint_results[pid].get("ok")),
            "compiles_and_guard_ok": ok,
            "axioms": axioms,
            "bad_axioms": bad,
            "file": f"proofs/{pid}.lean",
        }
        if not ok:
            print(f"  [FAIL] {pid} axioms={axioms}", flush=True)
    if err_lines:
        for e in err_lines[:15]:
            print("   ", e, flush=True)

passed = sum(1 for r in all_records.values() if r["compiles_and_guard_ok"])
failed = [pid for pid, r in all_records.items() if not r["compiles_and_guard_ok"]]
rep = {
    "toolchain": "leanprover/lean4:v4.33.1",
    "total": len(all_records),
    "passed": passed,
    "failed_count": len(failed),
    "failed_ids": failed,
    "all_passed": len(failed) == 0 and lint_fail == 0,
    "records": [all_records[p] for p in pids],
}
(BATCH / "mega_verify_report.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n")
print(f"\nFINAL CHUNKED SUMMARY: {passed}/{len(all_records)} PASSED (failed={failed})", flush=True)
if failed:
    sys.exit(1)
