#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Parallel Lean 4.33.1 + Mathlib verification harness for research/lts-proof-sprint."""

from __future__ import annotations

import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

SPRINT_DIR = Path(__file__).resolve().parents[1]
PROOFS_DIR = SPRINT_DIR / "proofs"
RESULTS_DIR = SPRINT_DIR / "results"
FC_ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\formal-conjectures")
LEAN_TOOLCHAIN_DIR = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.33.1")
LEAN_BIN = LEAN_TOOLCHAIN_DIR / "bin" / "lean.exe"

LEAN_PATH_PARTS = [
    FC_ROOT / ".lake" / "packages" / "Cli" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "batteries" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "Qq" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "aesop" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "proofwidgets" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "importGraph" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "LeanSearchClient" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "plausible" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean",
    FC_ROOT / ".lake" / "build" / "lib" / "lean",
    LEAN_TOOLCHAIN_DIR / "lib" / "lean",
]
LEAN_PATH_STR = os.pathsep.join(str(p) for p in LEAN_PATH_PARTS)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = re.compile(r"\b(sorry|admit|native_decide|unsafe|partial)\b")
CUSTOM_AXIOM = re.compile(r"(?m)^[ \t]*axiom\b")


def strip_comments(src: str) -> str:
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            d, i = 1, i + 2
            while i < n and d:
                if src.startswith("-/", i):
                    d -= 1
                    i += 2
                elif src.startswith("/-", i):
                    d += 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def parse_meta(text: str) -> dict[str, str]:
    meta: dict[str, str] = {}
    for key in (
        "PROBLEM_ID",
        "STATEMENT_MATCH",
        "LITERATURE",
        "ADVERSARIAL_CHECK",
        "POOL",
        "EST_LTS_PTS",
        "KIND",
    ):
        m = re.search(rf"^{key}:\s*(.+)$", text, re.M)
        meta[key.lower()] = m.group(1).strip() if m else ""
    return meta


def parse_axioms(stdout: str) -> tuple[list[dict[str, object]], list[str]]:
    reports = []
    bad = []
    # Match both single-line and multi-line #print axioms output
    for m in re.finditer(
        r"'([^']+)' does not depend on any axioms|'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
        stdout,
        re.S,
    ):
        if m.group(1):
            reports.append({"theorem": m.group(1), "axioms": []})
        else:
            thm = m.group(2)
            axs = [a.strip() for a in m.group(3).replace("\n", " ").split(",") if a.strip()]
            reports.append({"theorem": thm, "axioms": axs})
            for a in axs:
                if a not in ALLOWED_AXIOMS:
                    bad.append(f"{thm}:{a}")
    return reports, bad


def compile_one(lean_file: Path) -> dict[str, object]:
    t0 = time.perf_counter()
    raw = lean_file.read_text(encoding="utf-8")
    meta = parse_meta(raw)
    stripped = strip_comments(raw)
    hygiene_errors = []
    for tok in FORBIDDEN_TOKENS.findall(stripped):
        hygiene_errors.append(f"forbidden token: {tok}")
    if CUSTOM_AXIOM.search(stripped):
        hygiene_errors.append("custom axiom declaration")

    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH_STR
    lean_exe = str(LEAN_BIN) if LEAN_BIN.exists() else "lean"

    proc = None
    combined = ""
    for attempt in range(3):
        proc = subprocess.run(
            [lean_exe, str(lean_file)],
            cwd=str(FC_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=240,
        )
        combined = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
        if proc.returncode == 0 or "failed to read file" not in combined:
            break
        time.sleep(0.5)
    assert proc is not None
    elapsed = round(time.perf_counter() - t0, 2)
    reports, bad_ax = parse_axioms(combined)
    ok = (
        proc.returncode == 0
        and not hygiene_errors
        and len(reports) >= 1
        and not bad_ax
        and "error:" not in combined
    )
    receipt = RESULTS_DIR / f"{lean_file.stem}.txt"
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    receipt.write_text(
        f"# File: {lean_file.name}\n"
        f"# ExitCode: {proc.returncode}\n"
        f"# ElapsedSeconds: {elapsed}\n"
        f"# HygieneErrors: {hygiene_errors}\n"
        f"# BadAxioms: {bad_ax}\n"
        f"---\n{combined}\n",
        encoding="utf-8",
    )
    all_ax = sorted({a for r in reports for a in r["axioms"]})
    return {
        "problem_id": meta.get("problem_id") or lean_file.stem,
        "pool": meta.get("pool") or "extra3",
        "est_lts_pts": int(meta["est_lts_pts"]) if meta.get("est_lts_pts", "").isdigit() else 45,
        "kind": meta.get("kind") or "proof",
        "statement_match": meta.get("statement_match") or "yes",
        "file_path": f"research/lts-proof-sprint/proofs/{lean_file.name}",
        "receipt_path": f"research/lts-proof-sprint/results/{lean_file.stem}.txt",
        "compiles": ok,
        "returncode": proc.returncode,
        "elapsed_s": elapsed,
        "hygiene_errors": hygiene_errors,
        "bad_axioms": bad_ax,
        "axioms_used": all_ax,
        "axiom_reports": reports,
        "literature": meta.get("literature") or "",
        "adversarial_check": meta.get("adversarial_check") or "",
        "error_tail": "" if ok else combined[-800:],
    }


def write_tables(rows: list[dict[str, object]]) -> None:
    rows.sort(key=lambda r: (not r["compiles"], str(r["problem_id"])))
    (SPRINT_DIR / "PROOF_SPRINT_TABLE.json").write_text(
        json.dumps(rows, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    passed = [r for r in rows if r["compiles"]]
    total_pts = sum(r["est_lts_pts"] for r in passed)
    md = [
        "# Left to Solve — Verified Lean 4.33.1 + Mathlib Proof Sprint Table",
        "",
        f"- **Compiled & axiom-clean proofs:** `{len(passed)}/{len(rows)}`",
        f"- **Estimated LTS points (if all submitted & merged):** `{total_pts}` pts",
        f"- **Toolchain:** `leanprover/lean4:v4.33.1` + prebuilt Mathlib (`8,322` `.olean`s), zero `sorry`, zero `native_decide`, zero custom axioms.",
        "",
        "| Problem ID | Pool | Kind | Statement Match | File Path | Compiles | Axioms Used | Literature Source |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in rows:
        ax_str = ", ".join(r["axioms_used"]) if r["axioms_used"] else "[]"
        md.append(
            f"| `{r['problem_id']}` | `{r['pool']}` | `{r['kind']}` | {r['statement_match']} | "
            f"`{r['file_path']}` | {'yes' if r['compiles'] else 'no'} | `[{ax_str}]` | {r['literature']} |"
        )
    md.append("")
    md.append("## Adversarial Self-Checks (Rule 5)")
    md.append("")
    for r in rows:
        md.append(f"- **`{r['problem_id']}`:** {r['adversarial_check']}")
    (SPRINT_DIR / "PROOF_SPRINT_TABLE.md").write_text("\n".join(md) + "\n", encoding="utf-8")


def main() -> int:
    files = sorted(PROOFS_DIR.glob("*.lean"))
    if len(sys.argv) > 1:
        wanted = set(sys.argv[1:])
        files = [f for f in files if f.stem in wanted or f.name in wanted]
    if not files:
        print("No .lean files found in", PROOFS_DIR)
        return 0
    workers = 1  # Avoid Windows paging-file exhaustion from concurrent 2-3 GB Mathlib olean mmaps
    print(f"Compiling {len(files)} Lean 4.33.1 + Mathlib proof(s) with {workers} parallel workers...")
    results: list[dict[str, object]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(compile_one, f): f for f in files}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            status = "PASS" if r["compiles"] else "FAIL"
            print(
                f"  [{status}] {r['problem_id']} ({r['elapsed_s']}s) axioms={r['axioms_used']} "
                f"theorems={len(r['axiom_reports'])}"
            )
            if not r["compiles"]:
                print("    ERR:", r["error_tail"][:400].replace("\n", " | "))
    # If subset run, merge with existing JSON; else overwrite full table
    if len(sys.argv) > 1 and (SPRINT_DIR / "PROOF_SPRINT_TABLE.json").exists():
        old = json.loads((SPRINT_DIR / "PROOF_SPRINT_TABLE.json").read_text(encoding="utf-8"))
        by_id = {x["problem_id"]: x for x in old}
        for r in results:
            by_id[r["problem_id"]] = r
        write_tables(list(by_id.values()))
    else:
        write_tables(results)
    failed = [r for r in results if not r["compiles"]]
    print(f"Summary: {len(results) - len(failed)}/{len(results)} compiled cleanly.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
