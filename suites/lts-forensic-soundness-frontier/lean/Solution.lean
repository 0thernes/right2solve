-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  Solution.lean — Complete Zero-Sorry Proofs Matching `Challenge.lean` Verbatim.

  Zero Mathlib, zero `sorry`, zero `Classical.choice`.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier

namespace LtsFrontier.Solution

open LtsFrontier.SoundnessMetatheory
open LtsFrontier.Mo474314Refutation
open LtsFrontier.KaprekarCore
open LtsFrontier.KaprekarHomogeneous
open LtsFrontier.KaprekarCycles

theorem challenge_soundness_obstructions :
    ∀ L : Nat,
      (∃ e₁ e₂ : EncodedProp, PrefixCollides L e₁ e₂ ∧ ¬ (e₁.meaning ↔ e₂.meaning)) ∧
      (∃ (env : SemEnv) (s₁ s₂ : BareStmt),
        s₁.modId ≠ s₂.modId ∧ unqualifiedKey s₁ = unqualifiedKey s₂ ∧
        env s₁.modId s₁.sym s₁.template ∧ ¬ env s₂.modId s₂.sym s₂.template) ∧
      (∃ (A B C : Nat → Prop),
        (∀ x : Nat, A x → C x) ∧ ¬ (∀ x : Nat, (A x ∨ B x) → C x)) ∧
      (intendedFixedConstStmt ∧ ¬ autoImplicitFlippedStmt) :=
  four_soundness_obstructions_unified

theorem challenge_mo474314_refutation :
    (VertexConnected adjR 7 ∧ ¬ VertexConnected adjR 8 ∧ ValidColoring adjR 4 colorR) ∧
    (VertexConnected adjG 3 ∧ ¬ VertexConnected adjG 4 ∧ ¬ VertexConnected adjG 7 ∧
      (∀ x : V48, 7 ≤ degG x) ∧ degG (Sum.inl 6) = 7 ∧
      ¬ ∃ c : V48 → Fin 5, ValidColoring adjG 5 c) :=
  mo474314_complete_connectivity_refutation

theorem challenge_homogeneous_period_dichotomy :
    (∀ x : HVec, (homogStep x).u ≤ x.u) ∧
    (∀ (x : HVec) (L : Nat), 0 < L → homogIter L x = x →
      (∀ t : Nat, 2 * (homogIter t x).u ≤ (homogIter t x).v4) →
      homogIter 2 x = x ∨ homogIter 3 x = x) :=
  ⟨homogStep_u_monotone, homogStep_periodic_on_u_le_v4_period_2_or_3⟩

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
        (F5 (n - 7) : Int) + (F5 (n - 8) : Int) - (F5 (n - 9) : Int)) :=
  ⟨fiveFam_exact_period5, F5_reduced_gf_identity, F5_chai_wah_wu_order9_recurrence⟩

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
    (∀ n : Nat, 26 ≤ n → D3_apply (fun m => (F3 m : Int)) n = 0) :=
  ⟨unbal3_exact_period3, bal3Canon_exact_period3,
   F3_kauers_koutschan_gf_identity, F3_chai_wah_wu_order23_recurrence⟩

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
     kapIter 4 (histOf 62964) = some (histOf 62964)) :=
  ⟨sevenFam_exact_period7,
   ⟨by rw [fiveDigit_fourCycles_exact.1]; exact fiveDigit_fourCycles_exact.2.2.2.2.1,
    by rw [fiveDigit_fourCycles_exact.2.1]; exact fiveDigit_fourCycles_exact.2.2.2.2.2.2.2.2.1⟩⟩

end LtsFrontier.Solution
