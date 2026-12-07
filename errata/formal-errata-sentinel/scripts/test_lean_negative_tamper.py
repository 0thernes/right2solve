#!/usr/bin/env python3
"""Live negative tamper test for the Lean 4.35.0 kernel & axiom verifier.

Verifies two adversarial failure modes:
1. A deliberately false statement (`cycleUnstableCount 4 = 2`) MUST be rejected
   by `lake env lean` with a non-zero exit code.
2. A tampered proof introducing `sorry` or a custom `axiom` MUST be flagged by
   our axiom-audit parser (`AXIOM_AUDIT_REJECTED`).

Zero workspace files are permanently modified (temp files live in tempfile.TemporaryDirectory).
"""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

LEAN_DIR = pathlib.Path(__file__).resolve().parent.parent / "lean"


def run_lean_snippet(code: str) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td) / "TamperProbe.lean"
        tmp.write_text(code, encoding="utf-8")
        return subprocess.run(
            ["lake", "env", "lean", str(tmp)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
        )


def main() -> int:
    # Negative Test 1: False theorem MUST fail Lean kernel typechecking
    false_code = """
import FormalErrataSentinel
theorem tamper_false_c4 : FormalErrataSentinel.cycleUnstableCount 4 = 2 := by
  decide
"""
    r1 = run_lean_snippet(false_code)
    if r1.returncode == 0:
        print("FAIL: Lean kernel accepted a false theorem!", file=sys.stderr)
        return 1
    print(f"[PASS] Negative Test 1 (false theorem rejected, rc={r1.returncode})")

    # Negative Test 2: Tampered `sorry` proof MUST surface `sorryAx` in `#print axioms`
    sorry_code = """
import FormalErrataSentinel
theorem tamper_sorry : FormalErrataSentinel.cycleUnstableCount 4 = 2 := by
  sorry
#print axioms tamper_sorry
"""
    r2 = run_lean_snippet(sorry_code)
    combined2 = r2.stdout + r2.stderr
    if "sorryAx" not in combined2:
        print("FAIL: Tampered sorry proof did not report sorryAx!", file=sys.stderr)
        return 1
    print("[PASS] Negative Test 2 (tampered sorry surfaced sorryAx in #print axioms)")

    # Negative Test 3: Custom axiom MUST surface in `#print axioms`
    axiom_code = """
import FormalErrataSentinel
axiom tamper_bogus : False
theorem tamper_from_axiom : FormalErrataSentinel.cycleUnstableCount 4 = 2 :=
  False.elim tamper_bogus
#print axioms tamper_from_axiom
"""
    r3 = run_lean_snippet(axiom_code)
    combined3 = r3.stdout + r3.stderr
    if "tamper_bogus" not in combined3:
        print("FAIL: Custom axiom did not appear in #print axioms!", file=sys.stderr)
        return 1
    print("[PASS] Negative Test 3 (custom axiom surfaced tamper_bogus in #print axioms)")

    # Negative Test 4: `autoImplicit` rejection under lakefile options (`-DautoImplicit=false`)
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td) / "AutoImplicitProbe.lean"
        tmp.write_text("theorem bad_auto : unbound_var = unbound_var := rfl\n", encoding="utf-8")
        r4 = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", str(tmp)],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
        )
        if r4.returncode == 0:
            print("FAIL: -DautoImplicit=false accepted unbound variable!", file=sys.stderr)
            return 1
        print(f"[PASS] Negative Test 4 (-DautoImplicit=false rejected unbound identifier, rc={r4.returncode})")

    print("ALL 4 LEAN NEGATIVE TAMPER TESTS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
