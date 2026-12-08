-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.GreensOpenProblems.«75»

/-!
# Live-Unsolved Reduction Proof: `Green75.green_75.variants.exists_constant.R1.H1`

Machine-checked Lean 4.33.1 proof against `FormalConjectures` discharging the currently unsolved
collinear base case `H1` in `OMA.R_Green75_green_75_variants_exists_constant_R1`:
every collinear finite planar set `X` with `2 ≤ #X` admits a pair `p ≠ q` in `X` with
`imbalance X p q ≤ 0`.

Honest epistemic boundary: this discharges the collinear reduction hypothesis `H1`;
it does NOT claim to solve the open non-collinear Kupitz conjecture `H2` or parent `green_75.variants.exists_constant`.
-/

open scoped Finset
open Green75

namespace SovereignBridge.Green75R1H1

theorem proof_green75_exists_constant_R1_H1 :
    ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
      (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ ∀ x ∈ X, cross p q x = 0) →
        ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ C := by
  refine ⟨0, ?_⟩
  rintro X _ ⟨p, hp, q, hq, hpq, hcol⟩
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  have hl : leftCount X p q = 0 := by
    unfold leftCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl _
  have hr : rightCount X p q = 0 := by
    unfold rightCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl _
  simp [imbalance, hl, hr]

#print axioms proof_green75_exists_constant_R1_H1

end SovereignBridge.Green75R1H1
