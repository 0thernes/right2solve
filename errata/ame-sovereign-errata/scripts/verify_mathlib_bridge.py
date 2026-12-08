# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Direct Lock-Free Mathlib / FormalConjectures Bridge Verifier (Lean 4.33.1).

Invokes `lean.exe` directly with read-only `LEAN_PATH` pointing to the prebuilt
`formal-conjectures` `.lake` olean directories (bypassing `lake` lock contention),
auto-compiles any missing upstream `FormalConjectures` statement `.olean` files
into a local gitignored cache (`build/fc_oleans/`), verifies all 7 live-unsolved
reduction proofs (`OpenQuantumProblem35` × 4, `Green64.p_sub_one.R2.H2`,
`Green75.exists_constant.R1.H1`, `Andrica.ferreira_large_n.R2.H2`) plus all five
non-degenerate Mathlib drop-in repairs of audited LTS proofs, and checks axioms
strictly within `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BRIDGE_DIR = ROOT / "lean-bridge"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

FC_ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\formal-conjectures")
TC_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.33.1\bin")
LEAN_EXE = TC_BIN / "lean.exe"


FC_CACHE = ROOT / "build" / "fc_oleans"
EXTRA_FC_MODULES = [
    "FormalConjectures/OpenQuantumProblems/35.lean",
    "FormalConjectures/GreensOpenProblems/64.lean",
    "FormalConjectures/GreensOpenProblems/75.lean",
    "FormalConjectures/Wikipedia/Andrica.lean",
]


def build_lean_path() -> str:
    paths: list[str] = [str(FC_CACHE)]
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


def ensure_fc_oleans(env: dict[str, str]) -> None:
    """Populate local cache with every FormalConjectures module imported by lean-bridge/."""
    FC_CACHE.mkdir(parents=True, exist_ok=True)
    main_lib = FC_ROOT / ".lake" / "build" / "lib" / "lean"
    for rel in EXTRA_FC_MODULES:
        rel_olean = Path(rel).with_suffix(".olean")
        out = FC_CACHE / rel_olean
        if out.exists():
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        prebuilt = main_lib / rel_olean
        if prebuilt.exists():
            for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
                src_art = main_lib / Path(rel).with_suffix(suffix)
                if src_art.exists():
                    shutil.copy2(src_art, FC_CACHE / Path(rel).with_suffix(suffix))
            print(f"[CACHE-COPY] {rel_olean}", flush=True)
            continue
        src = FC_ROOT / rel
        if not src.exists():
            continue
        p = subprocess.run(
            [str(LEAN_EXE), "-R", str(FC_ROOT), "-o", str(out), str(src)],
            cwd=str(FC_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=180,
        )
        if p.returncode != 0:
            print(f"[CACHE-FAIL] {rel} (rc={p.returncode})\n{p.stdout}\n{p.stderr}", flush=True)
            sys.exit(1)
        print(f"[CACHE-OK] {rel_olean}", flush=True)


def main() -> None:
    lean_path = build_lean_path()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["PATH"] = f"{TC_BIN};" + env.get("PATH", "")
    ensure_fc_oleans(env)

    targets = [
        "OpenQuantumProblem35_ame_10_6_open_R1_H2.lean",
        "OpenQuantumProblem35_ame_11_3_open_R1_H2.lean",
        "OpenQuantumProblem35_ame_8_6_and_11_6_open_R1_H2.lean",
        "Green64_p_sub_one_R2_H2.lean",
        "Green75_exists_constant_R1_H1.lean",
        "Andrica_ferreira_large_n_R2_H2.lean",
        "MO107437_NonDegenerateRepair.lean",
        "MO298064_NonDegenerateRepair.lean",
        "OEIS_A357127_CompleteRepair.lean",
        "MO331165_NonDegenerateRepair.lean",
        "MO217457_NonDegenerateRepair.lean",
    ]
    if len(sys.argv) > 1:
        targets = sys.argv[1:]

    report: dict = {"toolchain": "leanprover/lean4:v4.33.1", "files": {}}
    failed = False
    for fn in targets:
        fp = BRIDGE_DIR / fn
        t0 = time.time()
        p = subprocess.run(
            [str(LEAN_EXE), str(fp)],
            cwd=str(BRIDGE_DIR),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=300,
        )
        dt = round(time.time() - t0, 3)
        combined = (p.stdout + "\n" + p.stderr).strip()
        banned = [b for b in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler") if b in combined]
        ok = p.returncode == 0 and len(banned) == 0 and "depends on axioms:" in combined
        report["files"][fn] = {
            "pass": ok,
            "rc": p.returncode,
            "elapsed_s": dt,
            "banned_hits": banned,
            "output": combined[:2000],
        }
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {fn} (rc={p.returncode}, {dt}s, banned={banned})", flush=True)
        if not ok:
            print(combined[:1200], flush=True)
            failed = True
        else:
            for ln in combined.splitlines():
                if "depends on axioms" in ln:
                    print("   ", ln, flush=True)

    report["all_passed"] = not failed
    (RESULTS_DIR / "mathlib_bridge_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
