-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  PalomarSolution.lean — Zero-Sorry, Zero-Classical.choice Proofs Matching
  `PalomarChallenge.lean` Token-for-Token.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier

namespace Palomar

open LtsFrontier.SoundnessMetatheory
open LtsFrontier.Mo474314Refutation
open LtsFrontier.KaprekarCore
open LtsFrontier.KaprekarHomogeneous
open LtsFrontier.KaprekarCycles

theorem palomar_1_four_soundness_obstructions :
    ∀ L : Nat,
      (∃ e₁ e₂ : EncodedProp, PrefixCollides L e₁ e₂ ∧ ¬ (e₁.meaning ↔ e₂.meaning)) ∧
      (∃ (env : SemEnv) (s₁ s₂ : BareStmt),
        s₁.modId ≠ s₂.modId ∧ unqualifiedKey s₁ = unqualifiedKey s₂ ∧
        env s₁.modId s₁.sym s₁.template ∧ ¬ env s₂.modId s₂.sym s₂.template) ∧
      (∃ (A B C : Nat → Prop),
        (∀ x : Nat, A x → C x) ∧ ¬ (∀ x : Nat, (A x ∨ B x) → C x)) ∧
      (intendedFixedConstStmt ∧ ¬ autoImplicitFlippedStmt) :=
  four_soundness_obstructions_unified

theorem palomar_2_mo474314_exact_connectivity_collapse :
    (VertexConnected adjR 7 ∧ ¬ VertexConnected adjR 8 ∧ ValidColoring adjR 4 colorR) ∧
    (VertexConnected adjG 3 ∧ ¬ VertexConnected adjG 4 ∧ ¬ VertexConnected adjG 7 ∧
      (∀ x : V48, 7 ≤ degG x) ∧ degG (Sum.inl 6) = 7 ∧
      ¬ ∃ c : V48 → Fin 5, ValidColoring adjG 5 c) :=
  mo474314_complete_connectivity_refutation

theorem palomar_3_homogeneous_kaprekar_unbounded_period_dichotomy :
    ∀ (x : HVec) (L : Nat), 0 < L → homogIter L x = x →
      (∀ t : Nat, 2 * (homogIter t x).u ≤ (homogIter t x).v4) →
      homogIter 2 x = x ∨ homogIter 3 x = x :=
  homogStep_periodic_on_u_le_v4_period_2_or_3

theorem palomar_4_oeis_a164736_six_families_and_order9_recurrence :
    (∀ (fam : Fin 6) (k t : Nat),
      kapIter 5 (fiveFam fam k t) = some (fiveFam fam k t) ∧
      kapIter 1 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 2 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 3 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
      kapIter 4 (fiveFam fam k t) ≠ some (fiveFam fam k t)) ∧
    (∀ (f1 f2 : Fin 6) (j1 j2 : Fin 5) (k1 t1 k2 t2 : Nat),
      shiftHist (fiveOrbit f1 j1) k1 t1 = shiftHist (fiveOrbit f2 j2) k2 t2 →
      f1 = f2 ∧ j1 = j2 ∧ k1 = k2 ∧ t1 = t2) ∧
    (∀ n : Nat, D5_red_apply (fun m => (F5 m : Int)) n = N5_red n) :=
  ⟨fun fam k t => (fiveFam_exact_period5 fam k t).2,
   fiveFam_complete_orbit_disjointness,
   F5_reduced_gf_identity⟩

theorem palomar_5_oeis_a164735_three_cycles_and_degree23_gf :
    (∀ a b c : Nat,
      ¬isBalanced (unbal3_s0 a b c) ∧
      kapIter 3 (unbal3_s0 a b c) = some (unbal3_s0 a b c) ∧
      kapIter 1 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c) ∧
      kapIter 2 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c)) ∧
    (∀ r0 m p r3 q k : Nat,
      isBalanced (bal3Canon r0 m p r3 q k) ∧
      kapIter 3 (bal3Canon r0 m p r3 q k) = some (bal3Canon r0 m p r3 q k) ∧
      kapIter 1 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k) ∧
      kapIter 2 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k)) ∧
    (∀ n : Nat, D3_apply (fun m => (F3 m : Int)) n = N3 n) :=
  ⟨fun a b c => (unbal3_exact_period3 a b c).2,
   bal3Canon_exact_period3,
   F3_kauers_koutschan_gf_identity⟩

theorem palomar_6_infinite_seven_cycle_family :
    ∀ t : Nat,
      (sevenFam t).width = 6 + 2 * t ∧
      kapIter 7 (sevenFam t) = some (sevenFam t) ∧
      kapIter 1 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 2 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 3 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 4 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 5 (sevenFam t) ≠ some (sevenFam t) ∧
      kapIter 6 (sevenFam t) ≠ some (sevenFam t) :=
  sevenFam_exact_period7

end Palomar
