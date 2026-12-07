# Erratum & Infinite Constructive Repair (`p ≡ 3 mod 4`): `mo-298064`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Problem ID:** `mo-298064` (`statements/mo-298064.lean`, `proofs/mo-298064.lean`)
- **Attribution / Context:** Credit `@con123-gif`, `@Cameron-Lyons`, `@25wrt2wrbr-max`, `@justusklocke-cloud`, `@yhay81`, PR #24510
- **Audit Taxonomy Class:** `gap` (degenerate `1 x 1` witness)

## Summary
`proofs/mo-298064.lean` refutes `|S_a(F_q, m, t)| ≤ |S_0(F_q, m, t)|` using the degenerate `1 x 1` case `m = 1, t = 1` where every nonzero `1 x 1` matrix automatically has nonzero trace.

## Machine-Checked Non-Degenerate Repair & Infinite Family
`lean-bridge/MO298064_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) proves the non-degenerate `2 x 2` rank-1 inversion over `ZMod 3` (`|S_0| = 0 < |S_1| = 4`). Moreover, `lean/LTSAudit/SymMatrixTraceRank.lean` (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0) proves the full infinite constructive family: for EVERY prime `p ≡ 3 (mod 4)` and every `a ≠ 0`, `|S_0(F_p, 2, 1)| = 0 < p + 1 = |S_a(F_p, 2, 1)|`, along with exact inversions over `F_2, F_3, F_5`.
