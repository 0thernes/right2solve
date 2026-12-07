# Lean Statement Fidelity Pointer

The canonical statement fidelity and non-vacuity audit for all 12 proof modules in `lean/LtsCausality/`, `lean/Challenge.lean` ↔ `lean/Solution.lean`, and `lean/PalomarChallenge.lean` ↔ `lean/PalomarSolution.lean` is maintained at the repository root in [`../STATEMENT_FIDELITY.md`](../STATEMENT_FIDELITY.md).

Summary of verified Lean 4.35.0 invariants:
- `lean/lean-toolchain`: `leanprover/lean4:v4.35.0` (zero Mathlib, zero external Lake dependencies)
- `lean/lakefile.toml`: `autoImplicit = false`, `relaxedAutoImplicit = false`
- `lean/VerifyAxioms.lean`: 60 headline theorems strictly in `[propext, Quot.sound]`, 0 `Classical.choice`, 9 zero-axiom theorems
- Six independent Lean kernels (`lean --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin` hard-error axiom gate): 6/6 PASS
- Blind signature locks: `Challenge.lean` == `Solution.lean` (7/7), `PalomarChallenge.lean` == `PalomarSolution.lean` (2/2)
- Negative tamper gate: `1032 = 160` rejected with `rc=1`
