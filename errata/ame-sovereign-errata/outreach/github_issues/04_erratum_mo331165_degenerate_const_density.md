# Erratum & Non-Degenerate Smooth Density Repair: `mo-331165`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Problem ID:** `mo-331165` (`statements/mo-331165.lean`, `proofs/mo-331165.lean`)
- **Attribution / Context:** Credit `@LDJAI`, `@Cameron-Lyons`, `@Genbox`, `@NathanNT`, PR #24394
- **Audit Taxonomy Class:** `gap` (degenerate constant-density witness `∇ρ ≡ 0`)

## Summary
`proofs/mo-331165.lean` refutes the solenoidal Lorentz-current alignment conjecture using constant density `ρ ≡ 1`, which trivially makes `∇ρ ≡ 0` everywhere.

## Machine-Checked Non-Degenerate Repair
`lean-bridge/MO331165_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) and `lean/LTSAudit/SolenoidalCurrentPDE.lean` (zero-Mathlib Lean 4.35.0) supply the smooth, strictly positive, non-constant density and velocity pair `ρ(x, y, z) = exp(x)` and `v(x, y, z) = (0, exp(-x), 0)`, for which `ρ v = (0, 1, 0)` is spatially constant (`div(B × ρv) ≡ 0` for all `B ≠ 0`), while `∇ρ = (exp(x), 0, 0) ≠ 0` and `v ⊥ ∇ρ` everywhere on `ℝ^3`.
