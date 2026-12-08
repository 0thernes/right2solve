-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.GreensOpenProblems.«64»

/-!
# Live-Unsolved Reduction Proof: `Green64.green_64.variants.p_sub_one.R2.H2`

Machine-checked Lean 4.33.1 proof against `FormalConjectures` discharging the currently unsolved
parity-transfer step `H2` in `OMA.R_Green64_green_64_variants_p_sub_one_R2`:
for every odd `m : ℕ` with `Even (Ω m)`, we have `Odd (Ω ((2 * m + 1) - 1))`.

Honest epistemic boundary: this discharges the structural parity-transfer hypothesis `H2`;
it does NOT claim to solve the open sieve step `H1` or the parent conjecture `green_64.variants.p_sub_one`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace SovereignBridge.Green64R2H2

theorem proof_green64_p_sub_one_R2_H2 :
    ∀ m : ℕ, Odd m → Even (Ω m) → Odd (Ω ((2 * m + 1) - 1)) := by
  intro m hodd heven
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hodd
  rw [Nat.add_sub_cancel, ArithmeticFunction.cardFactors_mul (by decide : (2 : ℕ) ≠ 0) hm0,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, add_comm]
  exact heven.add_one

#print axioms proof_green64_p_sub_one_R2_H2

end SovereignBridge.Green64R2H2
