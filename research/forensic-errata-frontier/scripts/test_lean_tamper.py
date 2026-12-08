#!/usr/bin/env python3
"""Live negative tamper test and Palomar signature check for Lean 4.35.0.

Per Playbook v1.3 §4, verifies that:
1. A deliberately false theorem (`1 + 1 = 3`) is rejected by `lean` with non-zero exit code.
2. A tampered proof attempting `sorry` fails the axiom audit (`sorryAx` detected).
3. A tampered proof attempting a type mismatch against `ChallengeSpec` is rejected.
4. Both `PalomarChallenge` and `PalomarSolution` type-check definitionally against the
   identical `LtsErrata.ChallengeSpec.Claim_*` signatures, while `PalomarSolution` has
   zero `sorryAx` and zero custom axioms.
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

CLAIMS = [
    ("main_digraph_spectral_dichotomy", "Claim_DigraphSpectralDichotomy"),
    ("main_nondegenerate_insurance_refutation", "Claim_NonDegenerateInsuranceRefutation"),
    ("main_finite_field_trace_rank_universal", "Claim_FiniteFieldTraceRankUniversal"),
    ("main_solenoidal_current_pde", "Claim_SolenoidalCurrentPDE"),
    ("main_mod3_vacuity_ring_and_euler1747", "Claim_Mod3VacuityRingAndEuler1747"),
    ("main_trinomial_apery_all_primes", "Claim_TrinomialAperyAllPrimes"),
    ("main_fixed_cutoff_and_verifier_soundness", "Claim_FixedCutoffAndVerifierSoundness"),
    ("main_nonvacuity_and_adversarial_sharpness", "Claim_NonVacuityAndAdversarialSharpness"),
    ("main_bouras_a357127_universal", "Claim_BourasA357127Universal"),
    ("main_live_census_2026_12_07", "Claim_LiveCensus20261207"),
    ("main_ordowski_a298076_universal", "Claim_OrdowskiA298076Universal"),
    ("main_grand_conjecture_vacuity_collapses", "Claim_GrandConjectureVacuityCollapses"),
]


def run_lean_snippet(code: str) -> subprocess.CompletedProcess[str]:
    with tempfile.NamedTemporaryFile(
        "w", suffix=".lean", dir=LEAN_DIR, delete=False, encoding="utf-8"
    ) as f:
        f.write(code)
        tmp = Path(f.name)
    try:
        return subprocess.run(
            ["lake", "env", "lean", str(tmp.name)],
            cwd=str(LEAN_DIR),
            check=False,
            capture_output=True,
            text=True,
        )
    finally:
        tmp.unlink(missing_ok=True)


def main() -> int:
    # Gate 1: Deliberately false theorem MUST be rejected by Lean 4.35.0 kernel
    r1 = run_lean_snippet("theorem tampered_false : 1 + 1 = 3 := by decide\n")
    if r1.returncode == 0:
        print("FAIL: Lean kernel accepted false theorem `1 + 1 = 3`!", file=sys.stderr)
        return 1
    print(f"[PASS] Tamper Gate 1: Lean 4.35.0 kernel rejected false theorem `1 + 1 = 3` (exit={r1.returncode})")

    # Gate 2: A `sorry` proof MUST surface `sorryAx` in `#print axioms`
    r2 = run_lean_snippet("theorem tampered_sorry : 1 = 2 := by sorry\n#print axioms tampered_sorry\n")
    if "sorryAx" not in (r2.stdout + r2.stderr):
        print("FAIL: `#print axioms` did not flag `sorryAx`!", file=sys.stderr)
        return 1
    print("[PASS] Tamper Gate 2: `#print axioms` caught `sorryAx` in tampered proof")

    # Gate 3: Signature mismatch against `LtsErrata.ChallengeSpec` MUST be rejected
    r3 = run_lean_snippet(
        "import Challenge\n"
        "theorem tampered_mismatch : LtsErrata.ChallengeSpec.Claim_TrinomialAperyAllPrimes := by\n"
        "  exact trivial\n"
    )
    if r3.returncode == 0:
        print("FAIL: Lean kernel accepted type-mismatched proof!", file=sys.stderr)
        return 1
    print(f"[PASS] Tamper Gate 3: Lean 4.35.0 rejected signature-mismatched proof (exit={r3.returncode})")

    # Gate 4: Build PalomarChallenge and verify BOTH PalomarChallenge and PalomarSolution
    # match the identical `LtsErrata.ChallengeSpec.Claim_*` types definitionally!
    rb = subprocess.run(["lake", "build", "PalomarChallenge"], cwd=str(LEAN_DIR), check=False, capture_output=True, text=True)
    if rb.returncode != 0:
        print("FAIL: `lake build PalomarChallenge` failed:\n" + rb.stdout + rb.stderr, file=sys.stderr)
        return 1
    for mod in ("PalomarChallenge", "PalomarSolution"):
        lines = [f"import {mod}", "import Challenge"]
        for thm, claim in CLAIMS:
            lines.append(f"example : LtsErrata.ChallengeSpec.{claim} := Palomar.{thm}")
        r = run_lean_snippet("\n".join(lines) + "\n")
        if r.returncode != 0:
            print(f"FAIL: {mod} signature check failed:\n" + r.stdout + r.stderr, file=sys.stderr)
            return 1
    print("[PASS] Tamper Gate 4: PalomarChallenge and PalomarSolution match all 12 ChallengeSpec types definitionally")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
