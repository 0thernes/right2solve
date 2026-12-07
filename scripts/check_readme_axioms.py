#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify lean/AXIOMS_VERBATIM.txt against forbidden axioms, Classical.choice,
live VerifyAxioms.lean output (when Lean/Lake is available), and README.md drift."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
AXIOMS_FILE = LEAN_DIR / "AXIOMS_VERBATIM.txt"
README_FILE = ROOT / "README.md"

ALLOWED_AXIOMS = {"propext", "Quot.sound"}
FORBIDDEN_TOKENS = (
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "_native",
    "bv_decide",
    "native_decide",
)
EXPECTED_DECLARATIONS = 48


def _find_lake() -> str | None:
    hit = shutil.which("lake")
    if hit:
        return hit
    suffix = ".exe" if os.name == "nt" else ""
    for cand in (
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / f"lake{suffix}",
        Path.home() / ".elan" / "bin" / f"lake{suffix}",
    ):
        if cand.exists():
            return str(cand)
    return None


def _normalize_axiom_lines(raw_text: str) -> list[str]:
    lines: list[str] = []
    for raw_ln in raw_text.replace("\r\n", "\n").splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        if raw_ln[:1].isspace() and lines:
            lines[-1] = f"{lines[-1]} {s}"
        else:
            lines.append(s)
    return lines


def verify_axioms_text(
    axioms_text: str,
    *,
    expected_count: int | None = EXPECTED_DECLARATIONS,
) -> list[str]:
    for tok in FORBIDDEN_TOKENS:
        if tok in axioms_text:
            raise AssertionError(f"Forbidden axiom/token {tok!r} detected in axiom output")

    lines = _normalize_axiom_lines(axioms_text)
    if expected_count is None:
        if not lines:
            raise AssertionError("No audited axiom lines found")
    elif len(lines) != expected_count:
        raise AssertionError(
            f"Expected {expected_count} audited axiom lines, found {len(lines)}"
        )

    for ln in lines:
        if re.fullmatch(r"'[^']+' does not depend on any axioms", ln):
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ln)
        if not m:
            raise AssertionError(f"Unrecognized axiom line format: {ln!r}")
        used = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
        extra = used - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(
                f"Disallowed axioms {sorted(extra)} on {m.group(1)} (allowed: {sorted(ALLOWED_AXIOMS)})"
            )
    return lines


def main() -> int:
    if not AXIOMS_FILE.is_file():
        print(f"[axioms-check] FAIL: missing {AXIOMS_FILE}", file=sys.stderr)
        return 1

    raw_bytes = AXIOMS_FILE.read_bytes()
    if b"\r\n" in raw_bytes:
        print(f"[axioms-check] FAIL: CRLF detected in {AXIOMS_FILE}", file=sys.stderr)
        return 1

    saved_text = raw_bytes.decode("utf-8")
    try:
        saved_lines = verify_axioms_text(saved_text)
    except AssertionError as exc:
        print(f"[axioms-check] FAIL (saved file): {exc}", file=sys.stderr)
        return 1

    lake_exe = _find_lake()
    skip_live = os.environ.get("RIGHT2SOLVE_SKIP_LIVE_LEAN") == "1"
    if lake_exe and not skip_live:
        env = os.environ.copy()
        tc_bin = str(Path(lake_exe).parent)
        elan_bin = str(Path.home() / ".elan" / "bin")
        sep = ";" if os.name == "nt" else ":"
        env["PATH"] = f"{tc_bin}{sep}{elan_bin}{sep}" + env.get("PATH", "")
        proc = subprocess.run(
            [lake_exe, "env", "lean", "VerifyAxioms.lean"],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
        if proc.returncode != 0:
            print(
                f"[axioms-check] FAIL: live VerifyAxioms.lean exited {proc.returncode}:\n{proc.stdout}\n{proc.stderr}",
                file=sys.stderr,
            )
            return 1
        live_lines = verify_axioms_text(proc.stdout)
        if live_lines != saved_lines:
            print(
                "[axioms-check] FAIL: lean/AXIOMS_VERBATIM.txt drifted from live VerifyAxioms.lean output!",
                file=sys.stderr,
            )
            return 1
        live_status = "live VerifyAxioms.lean parity confirmed"
    else:
        live_status = "live Lean skipped (no lake binary or RIGHT2SOLVE_SKIP_LIVE_LEAN=1)"

    readme_status = "README axiom markers absent (pre-Task-8)"
    if README_FILE.is_file():
        readme_txt = README_FILE.read_text(encoding="utf-8").replace("\r\n", "\n")
        start_mk = "<!-- LEAN_AXIOMS_START -->"
        end_mk = "<!-- LEAN_AXIOMS_END -->"
        if start_mk in readme_txt and end_mk in readme_txt:
            blk = readme_txt.split(start_mk, 1)[1].split(end_mk, 1)[0]
            m = re.search(r"```text\n(.*?)\n```", blk, flags=re.S)
            if not m:
                print("[axioms-check] FAIL: README axiom markers missing ```text code fence", file=sys.stderr)
                return 1
            readme_lines = _normalize_axiom_lines(m.group(1))
            if readme_lines != saved_lines:
                print("[axioms-check] FAIL: README.md axiom block drifted from lean/AXIOMS_VERBATIM.txt", file=sys.stderr)
                return 1
            readme_status = "README.md verbatim block matched"

    print(
        f"[axioms-check] PASS: {len(saved_lines)}/{EXPECTED_DECLARATIONS} theorems strictly within "
        f"{sorted(ALLOWED_AXIOMS)} (0 Classical.choice, 0 sorryAx); {live_status}; {readme_status}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
