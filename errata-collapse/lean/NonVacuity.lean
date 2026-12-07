-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse

/-!
# Non-Vacuity Witnesses for Every Hypothesis Bundle

Every headline theorem with hypotheses is instantiated on concrete non-trivial witnesses
to confirm that no premise is secretly uninhabited or contradictory.
-/

@[expose] public section

namespace LTSErrataCollapse.NonVacuity

open LTSErrataCollapse.E1
open LTSErrataCollapse.E3
open LTSErrataCollapse.E4
open LTSErrataCollapse.E5
open LTSErrataCollapse.FO
open LTSErrataCollapse.EF
open LTSErrataCollapse.Collapse

/-- Non-vacuity of E1 semantic predicate hypotheses (`P` satisfiable, `Q` unsatisfiable). -/
theorem nv_e1_semantic :
    ∃ (P Q : (Nat → Nat) → Prop), (∃ f, P f) ∧ (∀ f, ¬ Q f) :=
  ⟨fun _ => True, fun _ => False, ⟨id, True.intro⟩, fun _ h => h⟩

/-- Non-vacuity of E3: concrete additive homomorphism `ℤ × ℤ → ℤ`. -/
def sampleAddHom : AddHomZ2Z where
  toFun p := p.1 + 2 * p.2
  map_add a b := by omega

theorem nv_e3_addhom_inhabited : Nonempty AddHomZ2Z := ⟨sampleAddHom⟩

/-- Non-vacuity of E4: `(0, 1)` satisfies `NormalizedP1Zero` and `(0, 1, 7)` satisfies `NormalizedP2Zero`. -/
theorem nv_e4_points_inhabited :
    NormalizedP1Zero (0, 1) ∧ NormalizedP2Zero (0, 1, 7) := by
  refine ⟨⟨rfl, ?_, by omega⟩, (e4_repaired_n_ge_2_infinite_points.2.1 7)⟩
  unfold Primitive2
  decide

/-- Non-vacuity of E5: repaired polygons exist for `n = 3` and `n = 4`. -/
theorem nv_e5_repaired_polygons :
    Nonempty (RepairedPolygon 3) ∧ Nonempty (RepairedPolygon 4) :=
  ⟨⟨repairedTriangle⟩, ⟨repairedSquare⟩⟩

/-- Non-vacuity of `EdgelessTW0Decomp` on `m = 3`. -/
theorem nv_fo_tw0_decomp : Nonempty (EdgelessTW0Decomp 3) :=
  ⟨edgelessHasTW0 3 (by omega)⟩

/-- Non-vacuity of Track B `IsOrderInvariant` on `c = 0`:
`hasOrderPair` uses `<` nontrivially (false on `m = 1`, true on `m = 2`). -/
theorem nv_collapse_nontrivial_order_invariant :
    IsOrderInvariant 0 hasOrderPair ∧
    ¬ OrderedSentence.eval (fun i => Fin.elim0 i) (stdSLO 1) hasOrderPair ∧
    OrderedSentence.eval (fun i => Fin.elim0 i) (stdSLO 2) hasOrderPair := by
  refine ⟨hasOrderPair_isOrderInvariant, ?_, ?_⟩
  · rw [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]; decide
  · rw [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]; decide

/-- Helper: `OrderedFormula.and` evaluates to conjunction. -/
theorem ordered_eval_and {c m k : Nat} (L : Coloring c m) (ord : SLO m)
    (ρ : Fin k → Fin m) (φ ψ : OrderedFormula c k) :
    (OrderedFormula.and φ ψ).eval L ord ρ ↔ (φ.eval L ord ρ ∧ ψ.eval L ord ρ) := by
  rw [OrderedFormula.eval_iff_evalBool, OrderedFormula.eval_iff_evalBool,
      OrderedFormula.eval_iff_evalBool]
  simp only [OrderedFormula.and, OrderedFormula.not, OrderedFormula.evalBool]
  cases φ.evalBool L ord ρ <;> cases ψ.evalBool L ord ρ <;> simp

/-- Non-vacuity of Track B for `c = 1`: `(∃ x, color 0 x) ∧ (∃ x y, x < y)` is genuinely
order-invariant and exercises BOTH color predicates AND the linear order `<`. -/
def hasRedAndTwo : OrderedSentence 1 :=
  OrderedFormula.and
    (.ex (.col ⟨0, by omega⟩ ⟨0, by omega⟩))
    (.ex (.ex (.lt ⟨1, by omega⟩ ⟨0, by omega⟩)))

theorem nv_hasRedAndTwo_order_invariant : IsOrderInvariant 1 hasRedAndTwo := by
  intro m L o₁ o₂
  have hchar : ∀ (ord : SLO m),
      OrderedSentence.eval L ord hasRedAndTwo ↔
      (∃ x : Fin m, L ⟨0, by omega⟩ x = true) ∧ (∃ x y : Fin m, x ≠ y) := by
    intro ord
    unfold OrderedSentence.eval hasRedAndTwo
    rw [ordered_eval_and]
    dsimp [OrderedFormula.eval, extendEnv]
    constructor
    · intro ⟨hred, ⟨x, y, hlt⟩⟩
      refine ⟨hred, x, y, fun heq => ?_⟩
      subst heq; rw [ord.irrefl x] at hlt; cases hlt
    · intro ⟨hred, ⟨x, y, hne⟩⟩
      refine ⟨hred, ?_⟩
      rcases ord.trichot x y with heq | hxy | hyx
      · exact absurd heq hne
      · exact ⟨x, y, hxy⟩
      · exact ⟨y, x, hyx⟩
  rw [hchar o₁, hchar o₂]

end LTSErrataCollapse.NonVacuity
