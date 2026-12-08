-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse

/-!
# Verified Solution Module (`Solution.lean`)

Discharges every theorem declared in `Challenge.lean` with zero `sorry`, zero `admit`,
zero `native_decide`, and zero custom axioms, verified across all 6 bundled Lean 4.35.0 kernels.
-/

@[expose] public section

open LTSErrataCollapse.E1
open LTSErrataCollapse.E2
open LTSErrataCollapse.E3
open LTSErrataCollapse.E4
open LTSErrataCollapse.E5
open LTSErrataCollapse.E6
open LTSErrataCollapse.E8
open LTSErrataCollapse.FO
open LTSErrataCollapse.EF
open LTSErrataCollapse.Collapse
open LTSErrataCollapse.Sharpness

theorem lts_erratum_e1_vacuity :
    ∃ g : AnalyticGeneratorSchema Empty Nat,
      g.f = (fun _ => 0) ∧ g.isAnalyticOnDomain ∧ g.specialValuesGenerateAllAbelianExtensions :=
  e1_vacuous_on_empty_type

theorem lts_erratum_e2_universal_refutability :
    ∀ (FinalState : Type) (IsTarget : FinalState → Prop),
      ¬ UniversalEvolutionClaim IsTarget :=
  fun FinalState IsTarget => e2_universal_model_refutable FinalState IsTarget

theorem lts_erratum_e3_bost_degeneracy :
    ¬ IsT2 (indiscreteTop Bool) ∧
    (∀ φ : AddHomZ2Z, ¬ (∀ x y, φ.toFun x = φ.toFun y → x = y)) :=
  e3_bost_indiscrete_degeneracy

theorem lts_erratum_e4_manin_boundary_and_repair :
    (∀ p : Int × Int, NormalizedP1Zero p → p = (0, 1)) ∧
    (¬ (2 ≤ (1 : Nat))) ∧
    (∀ k : Nat, NormalizedP2Zero (0, 1, (k : Int))) :=
  ⟨e4_p1_zero_unique,
   e4_repaired_n_ge_2_infinite_points.1,
   e4_repaired_n_ge_2_infinite_points.2.1⟩

theorem lts_erratum_e5_holyhedron_precedence_and_repair :
    (∀ n : Nat, ¬ Nonempty (BuggyPolygon n)) ∧
    Nonempty (RepairedPolygon 3) ∧
    Nonempty (RepairedPolygon 4) :=
  e5_holyhedron_precedence_and_repair

theorem lts_erratum_e6_shadowing_and_witness_refutation :
    (∀ c φ, IsOrderInvariantBuggy c φ) ∧
    ¬ IsOrderInvariant 1 phiLTS ∧
    ¬ ∃ ψ : UnorderedSentence 1,
        ∀ L : Coloring 1 2,
          OrderedSentence.eval L (stdSLO 2) phiLTS ↔ UnorderedSentence.eval L ψ :=
  ⟨e6_universal_shadowing_collapse,
   e6_phiLTS_not_order_invariant,
   e6_phiLTS_not_unordered_definable⟩

theorem lts_erratum_e8_pivot_triangulation_and_repair :
    (∀ n, ∃ (S : (Fin n → Int) → Prop) (p : Fin 0 → (Fin n → Int)),
      InjOn (distVec p) S ∧ ¬ (n + 1 ≤ 0)) ∧
    (∀ p : Fin 1 → (Fin 1 → Int), ¬ InjOn (distVec p) (fun _ => True)) ∧
    (∀ n, InjOn (distVec (simplexPivots n)) (fun _ => True)) :=
  e8_pivot_triangulation_erratum_and_repair

theorem lts_erratum_e8_exact_global_triangulation_iff :
    ∀ (n m : Nat), 1 ≤ n →
      ((∃ p : Fin m → (Fin n → Int), InjOn (distVec p) (fun _ => True)) ↔ n + 1 ≤ m) :=
  e8_exact_global_triangulation_iff

theorem frontier_b2_ef_threshold_invariance :
    ∀ (c m₁ m₂ : Nat) (L₁ : Coloring c m₁) (L₂ : Coloring c m₂) (φ : OrderedSentence c),
      (∀ t : Nat, t < 2 ^ c → threshEq (2 ^ φ.qrank - 1) (blockCount L₁ t) (blockCount L₂ t)) →
      (OrderedSentence.eval L₁ (blockOrder L₁) φ ↔ OrderedSentence.eval L₂ (blockOrder L₂) φ) :=
  fun _ _ _ L₁ L₂ φ hprof => ef_sentence_threshold_invariant L₁ L₂ φ hprof

theorem frontier_b4_order_invariant_collapse_tw0 :
    ∀ (c : Nat) (φ : OrderedSentence c),
      IsOrderInvariant c φ →
      ∀ (m : Nat) (L : Coloring c m) (ord : SLO m),
        OrderedSentence.eval L ord φ ↔ UnorderedSentence.eval L (compileToUnordered c φ) :=
  order_invariant_collapse_tw0

theorem frontier_b5_ef_threshold_sharp :
    ∀ (q : Nat), 1 ≤ q →
      ∃ ψ : OrderedSentence 0,
        ψ.qrank = q ∧
        ¬ OrderedSentence.eval (emptyColoring (2 ^ q - 2)) (stdSLO (2 ^ q - 2)) ψ ∧
        OrderedSentence.eval (emptyColoring (2 ^ q - 1)) (stdSLO (2 ^ q - 1)) ψ :=
  ef_threshold_sharp
