-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  Challenge.lean — Formal Challenge Specification (Intentional `sorry` Targets).

  Excluded from `defaultTargets` in `lakefile.toml`; paired with `Solution.lean`
  for automated comparator / statement-fidelity verification.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier

namespace LtsFrontier.Challenge

open LtsFrontier.SoundnessMetatheory
open LtsFrontier.Mo474314Refutation
open LtsFrontier.KaprekarCore
open LtsFrontier.KaprekarHomogeneous
open LtsFrontier.KaprekarCycles

/-- Challenge 1: Four formal soundness obstructions in proof-reuse indexing & Lean pipelines. -/
theorem challenge_soundness_obstructions :
    ∀ L : Nat,
      (∃ e₁ e₂ : EncodedProp, PrefixCollides L e₁ e₂ ∧ ¬ (e₁.meaning ↔ e₂.meaning)) ∧
      (∃ (env : SemEnv) (s₁ s₂ : BareStmt),
        s₁.modId ≠ s₂.modId ∧ unqualifiedKey s₁ = unqualifiedKey s₂ ∧
        env s₁.modId s₁.sym s₁.template ∧ ¬ env s₂.modId s₂.sym s₂.template) ∧
      (∃ (A B C : Nat → Prop),
        (∀ x : Nat, A x → C x) ∧ ¬ (∀ x : Nat, (A x ∨ B x) → C x)) ∧
      (intendedFixedConstStmt ∧ ¬ autoImplicitFlippedStmt) := by
  sorry

/-- Challenge 2: Complete connectivity refutation of `Mo474314Disproof.graphG`
(Zenodo 10.5281/zenodo.24770135): `κ(graphR) = 7`, `χ(graphR) = 4`, yet `κ(graphG) = 3`
and `χ(graphG) ≥ 6`. -/
theorem challenge_mo474314_refutation :
    (VertexConnected adjR 7 ∧ ¬ VertexConnected adjR 8 ∧ ValidColoring adjR 4 colorR) ∧
    (VertexConnected adjG 3 ∧ ¬ VertexConnected adjG 4 ∧ ¬ VertexConnected adjG 7 ∧
      (∀ x : V48, 7 ≤ degG x) ∧ degG (Sum.inl 6) = 7 ∧
      ¬ ∃ c : V48 → Fin 5, ValidColoring adjG 5 c) := by
  sorry

/-- Challenge 3: Global homogeneous Kaprekar Lyapunov monotonicity and complete
unbounded-period dichotomy on `{2*u ≤ v4}`: EVERY periodic orbit of ANY length `L ≥ 1`
has period dividing 2 or 3. -/
theorem challenge_homogeneous_period_dichotomy :
    (∀ x : HVec, (homogStep x).u ≤ x.u) ∧
    (∀ (x : HVec) (L : Nat), 0 < L → homogIter L x = x →
      (∀ t : Nat, 2 * (homogIter t x).u ≤ (homogIter t x).v4) →
      homogIter 2 x = x ∨ homogIter 3 x = x) := by
  sorry

/-- Challenge 4: Complete OEIS A164736 5-cycle families (all 6 disjoint two-parameter families),
degree-9 generating function, and Chai Wah Wu's order-9 recurrence for all `n ≥ 16`. -/
theorem challenge_oeis_a164736_five_cycles :
    (∀ (fam : Fin 6) (k t : Nat),
      (fiveFam fam k t).width = fiveBaseWidth fam + 9 * k + 2 * t ∧
      kapIter 5 (fiveFam fam k t) = some (fiveFam fam k t) ∧
      kapIter 1 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 2 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 3 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 4 (fiveFam fam k t) ≠ some (fiveFam fam k t)) ∧
    (∀ n : Nat, D5_red_apply (fun m => (F5 m : Int)) n = N5_red n) ∧
    (∀ n : Nat, 16 ≤ n →
      (F5 n : Int) = (F5 (n - 1) : Int) + (F5 (n - 2) : Int) - 2 * (F5 (n - 3) : Int) +
        (F5 (n - 4) : Int) + (F5 (n - 5) : Int) - 2 * (F5 (n - 6) : Int) +
        (F5 (n - 7) : Int) + (F5 (n - 8) : Int) - (F5 (n - 9) : Int)) := by
  sorry

/-- Challenge 5: Complete OEIS A164735 unbalanced + balanced 3-cycle families,
Kauers–Koutschan degree-23 generating function, and Chai Wah Wu order-23 recurrence. -/
theorem challenge_oeis_a164735_three_cycles :
    (∀ a b c : Nat,
      (unbal3_s0 a b c).width = 8 + 2 * (a + b + c) ∧
      ¬isBalanced (unbal3_s0 a b c) ∧
      kapIter 3 (unbal3_s0 a b c) = some (unbal3_s0 a b c) ∧
      kapIter 1 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c) ∧
      kapIter 2 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c)) ∧
    (∀ r0 m p r3 q k : Nat,
      isBalanced (bal3Canon r0 m p r3 q k) ∧
      kapIter 3 (bal3Canon r0 m p r3 q k) = some (bal3Canon r0 m p r3 q k) ∧
      kapIter 1 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k) ∧
      kapIter 2 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k)) ∧
    (∀ n : Nat, D3_apply (fun m => (F3 m : Int)) n = N3 n) ∧
    (∀ n : Nat, 26 ≤ n → D3_apply (fun m => (F3 m : Int)) n = 0) := by
  sorry

/-- Challenge 6: Infinite 7-cycle family (`6 + 2t`) for all `t : Nat` and both 5-digit 4-cycles. -/
theorem challenge_seven_and_four_cycles :
    (∀ t : Nat,
      (sevenFam t).width = 6 + 2 * t ∧
      kapIter 7 (sevenFam t) = some (sevenFam t) ∧
      kapIter 1 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 2 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 3 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 4 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 5 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 6 (sevenFam t) ≠ some (sevenFam t)) ∧
    (kapIter 4 (histOf 61974) = some (histOf 61974) ∧
     kapIter 4 (histOf 62964) = some (histOf 62964)) := by
  sorry

end LtsFrontier.Challenge
