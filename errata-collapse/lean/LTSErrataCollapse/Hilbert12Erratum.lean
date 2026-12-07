-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E1: Phantom-Predicate Record Vacuity (`wpc-hilbert-twelfth-problem`)

Audits the schema pattern in `lefttosolve2/open-math-agents` commit `c9fb3b6d83a4`
(`statements/wpc-hilbert-twelfth-problem.lean`, credit `@JosiahMcj`).
When a structure bundles unconstrained `Prop` fields (`isAnalyticOnDomain : Prop` and
`specialValuesGenerateAllAbelianExtensions : Prop`), an existential theorem over that
structure is universally provable for every carrier type `K` (including `Empty`) and
every trivial map (such as the constant zero map), using zero axioms.
-/

@[expose] public section

namespace LTSErrataCollapse.E1

universe u v

/-- Minimal zero-Mathlib mirror of the LTS `NumberField` wrapper record. -/
structure NumberFieldSchema (K : Type u) where
  isNumberField : Prop

/-- Minimal zero-Mathlib mirror of the LTS `AnalyticGenerator` record, where both
mathematical obligations are unconstrained `Prop` fields rather than semantic predicates. -/
structure AnalyticGeneratorSchema (K : Type u) (Dom : Type v) where
  f : Dom → Dom
  isAnalyticOnDomain : Prop
  specialValuesGenerateAllAbelianExtensions : Prop

/-- **Erratum E1 (Meta-Vacuity Theorem):** For every carrier type `K`, every domain
type `Dom`, and every `NumberFieldSchema K` (even when `K = Empty` or
`isNumberField = False`), the existential claim holds trivially via `f := id` and
`True` for both phantom `Prop` fields. -/
theorem e1_phantom_predicate_vacuity
    (K : Type u) (Dom : Type v) (_ : NumberFieldSchema K) :
    ∃ g : AnalyticGeneratorSchema K Dom,
      g.isAnalyticOnDomain ∧ g.specialValuesGenerateAllAbelianExtensions :=
  ⟨⟨id, True, True⟩, True.intro, True.intro⟩

/-- Even for the uninhabited type `Empty` with a constant zero map on `Nat`, the schema
yields a valid proof witness. -/
theorem e1_vacuous_on_empty_type :
    ∃ g : AnalyticGeneratorSchema Empty Nat,
      g.f = (fun _ => 0) ∧
      g.isAnalyticOnDomain ∧
      g.specialValuesGenerateAllAbelianExtensions :=
  ⟨⟨fun _ => 0, True, True⟩, rfl, True.intro, True.intro⟩

/-- Contrast: once predicates are external semantic functions `P Q : (Dom → Dom) → Prop`,
an existential claim is NOT universally provable when `Q` is unsatisfiable. -/
theorem e1_semantic_predicate_nonvacuous
    (Dom : Type) (P Q : (Dom → Dom) → Prop)
    (hQ : ∀ f, ¬ Q f) :
    ¬ (∃ f : Dom → Dom, P f ∧ Q f) := by
  intro ⟨f, _, hQf⟩
  exact hQ f hQf

end LTSErrataCollapse.E1
