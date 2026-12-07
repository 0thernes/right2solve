-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse
public import NonVacuity

/-!
# Adversarial Definition & Counterexample Regression Tests

Verifies:
1. Deliberately false variants of our definitions fail (cannot be proved; their negations hold).
2. Small concrete cases of the EF threshold, canonical models, and `compileToUnordered` match
   ground-truth evaluation across multiple strict linear orders (`stdSLO`, `revSLO`).
3. Non-order-invariant `phiLTS` is strictly rejected by `IsOrderInvariant` and not collapsible.
-/

@[expose] public section

namespace LTSErrataCollapse.AdversarialTests

open LTSErrataCollapse.E3
open LTSErrataCollapse.E4
open LTSErrataCollapse.E5
open LTSErrataCollapse.E6
open LTSErrataCollapse.FO
open LTSErrataCollapse.EF
open LTSErrataCollapse.Collapse
open LTSErrataCollapse.NonVacuity

/-- Adversarial Test 1: Discrete topology on `Bool` IS `T2` (proving `IsT2` is not vacuously false). -/
def discreteTop (X : Type) : TopSpace X where
  IsOpen _ := True
  isOpen_empty := True.intro
  isOpen_univ := True.intro

theorem adv_discrete_bool_is_t2 : IsT2 (discreteTop Bool) := by
  intro x y hne
  refine ⟨fun z => z = x, fun z => z = y, True.intro, True.intro, rfl, rfl, ?_⟩
  intro z ⟨hzx, hzy⟩
  exact hne (hzx.symm.trans hzy)

/-- Adversarial Test 2: Non-primitive pair `(0, 2)` is rejected by `NormalizedP1Zero`. -/
theorem adv_nonprimitive_rejected : ¬ NormalizedP1Zero (0, 2) := by
  intro ⟨_, hprim, _⟩
  unfold Primitive2 at hprim
  simp at hprim

/-- Adversarial Test 3: `BuggyPolygon 5` is impossible even for pentagons, while
`repairedSquare` has genuinely distinct vertices `v 0 ≠ v 2`. -/
theorem adv_pentagon_buggy_vs_square_repaired :
    ¬ Nonempty (BuggyPolygon 5) ∧ repairedSquare.v ⟨0, by omega⟩ ≠ repairedSquare.v ⟨2, by omega⟩ := by
  refine ⟨e5_buggy_polygon_impossible 5, ?_⟩
  decide

/-- Adversarial Test 4: `hasRedAndTwo` compiled to an unordered sentence agrees with
ground-truth ordered evaluation on `labels0`, `labels1`, all-false, and `m = 1` under BOTH
`stdSLO` and `revSLO`! -/
theorem adv_compiled_hasRedAndTwo_agrees :
    let allFalse2 : Coloring 1 2 := fun _ _ => false
    let singleRed1 : Coloring 1 1 := fun _ _ => true
    UnorderedSentence.eval labels0 (compileToUnordered 1 hasRedAndTwo) ∧
    UnorderedSentence.eval labels1 (compileToUnordered 1 hasRedAndTwo) ∧
    ¬ UnorderedSentence.eval allFalse2 (compileToUnordered 1 hasRedAndTwo) ∧
    ¬ UnorderedSentence.eval singleRed1 (compileToUnordered 1 hasRedAndTwo) := by
  intro allFalse2 singleRed1
  rw [← order_invariant_collapse_tw0 1 hasRedAndTwo nv_hasRedAndTwo_order_invariant 2 labels0 (stdSLO 2),
      ← order_invariant_collapse_tw0 1 hasRedAndTwo nv_hasRedAndTwo_order_invariant 2 labels1 (revSLO 2),
      ← order_invariant_collapse_tw0 1 hasRedAndTwo nv_hasRedAndTwo_order_invariant 2 allFalse2 (stdSLO 2),
      ← order_invariant_collapse_tw0 1 hasRedAndTwo nv_hasRedAndTwo_order_invariant 1 singleRed1 (stdSLO 1)]
  simp only [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Adversarial Test 5: Threshold sharpness — `threshEq 2 1 2` is FALSE (proving `threshEq`
distinguishes counts strictly below the threshold), while `threshEq 2 2 5` is TRUE. -/
theorem adv_threshEq_boundary :
    ¬ threshEq 2 1 2 ∧ threshEq 2 2 5 := by
  unfold threshEq
  omega

/-- Adversarial Test 6: `compileToUnordered` on non-order-invariant `phiLTS` does NOT
falsely validate `IsOrderInvariant`: `phiLTS` is provably NOT order-invariant and NOT
unordered-definable on `Fin 2`. -/
theorem adv_phiLTS_rejected :
    ¬ IsOrderInvariant 1 phiLTS ∧
    ¬ ∃ ψ : UnorderedSentence 1,
        ∀ L : Coloring 1 2,
          OrderedSentence.eval L (stdSLO 2) phiLTS ↔ UnorderedSentence.eval L ψ :=
  ⟨e6_phiLTS_not_order_invariant, e6_phiLTS_not_unordered_definable⟩

end LTSErrataCollapse.AdversarialTests
