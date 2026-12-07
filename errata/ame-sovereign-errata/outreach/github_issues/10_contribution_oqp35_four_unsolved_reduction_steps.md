# Contribution Offer: Machine-Checked Proofs for All 4 Unsolved `OpenQuantumProblem35` `R1.H2` Steps

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Reduction Targets:**
  - `OpenQuantumProblem35.ame_10_6_open.R1.H2` (reduction PR #140121, credit `@tongenspace`)
  - `OpenQuantumProblem35.ame_11_3_open.R1.H2` (reduction PR #140141, credit `@tongenspace`)
  - `OpenQuantumProblem35.ame_8_6_open.R1.H2` (reduction PR #165619, credit `@webtrading111`)
  - `OpenQuantumProblem35.ame_11_6_open.R1.H2` (reduction PR #167453, credit `@webtrading111`)
- **Audit Taxonomy Class:** Constructive Frontier Contribution

## Summary
At commit `9db35619ffed296f7d6feac02667428f597e31d8`, four of the eight `OpenQuantumProblem35.*.R1` reduction trees (`ame_8_4`, `ame_8_10`, `ame_10_10`, `ame_12_10`) already have merged `H2` proofs, while the remaining four (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`) still have open `H2` obligations.

We have independently proved **all four** remaining `H2` steps in Lean 4.33.1 against `FormalConjectures` (zero `sorryAx`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `lean-bridge/OpenQuantumProblem35_ame_10_6_open_R1_H2.lean` — Even-cut complement symmetry (`A * Aᴴ = c • 1 -> Aᴴ * A = c • 1`) + automatic trace normalization + permutation invariance.
2. `lean-bridge/OpenQuantumProblem35_ame_11_3_open_R1_H2.lean` — General Frobenius-distance Scott purity identity `∑ ‖ρ - I/d^m‖^2 = Tr(ρ^2) - d^{-m}` and equality characterization.
3. `lean-bridge/OpenQuantumProblem35_ame_8_6_and_11_6_open_R1_H2.lean` — Discrete Heisenberg–Weyl character orthogonality and Fourier inversion over `(Fin m -> Fin d)` (discharging both `ame_8_6_open.R1.H2` and `ame_11_6_open.R1.H2`).

*(Scope note: these PRs discharge the four open structural `H2` reduction steps; the parent open AME existence conjectures remain open at their `H1` leaves.)*
