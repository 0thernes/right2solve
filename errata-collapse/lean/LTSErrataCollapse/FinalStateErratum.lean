-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E2: Unconstrained Abstract Model Refutability (`wpc-final-state-conjecture`)

Audits `statements/wpc-final-state-conjecture.lean` at commit `c9fb3b6d83a4`
(credit `@ordinarybob`). Because `PhysicalModel` quantifies universally over an
arbitrary abstract record whose `Data`, admissibility predicates, and `evolvesTo`
relation are unconstrained by Einstein's vacuum field equations, the universal
statement is refutable for *every* `FinalState` type and *every* target predicate.
-/

@[expose] public section

namespace LTSErrataCollapse.E2

universe u

/-- Minimal zero-Mathlib mirror of the LTS `PhysicalModel` schema. -/
structure PhysicalModelSchema (FinalState : Type u) where
  Data : Type
  isGeneric : Data → Prop
  isAsymptoticallyFlat : Data → Prop
  isVacuum : Data → Prop
  evolvesTo : Data → FinalState → Prop

/-- The LTS universal claim schema over arbitrary abstract models. -/
def UniversalEvolutionClaim {FinalState : Type u} (IsTarget : FinalState → Prop) : Prop :=
  ∀ M : PhysicalModelSchema FinalState,
    ∀ d : M.Data,
      M.isGeneric d → M.isAsymptoticallyFlat d → M.isVacuum d →
      ∃ s : FinalState, IsTarget s ∧ M.evolvesTo d s

/-- **Erratum E2 (Universal Refutability Theorem):** Regardless of the definition of
`FinalState` or `IsTarget`, the unconstrained universal claim is unconditionally false. -/
theorem e2_universal_model_refutable
    (FinalState : Type u) (IsTarget : FinalState → Prop) :
    ¬ UniversalEvolutionClaim IsTarget := by
  intro h
  let trivialModel : PhysicalModelSchema FinalState :=
    { Data := Unit
      isGeneric := fun _ => True
      isAsymptoticallyFlat := fun _ => True
      isVacuum := fun _ => True
      evolvesTo := fun _ _ => False }
  obtain ⟨_, _, hfalse⟩ := h trivialModel () True.intro True.intro True.intro
  exact hfalse

/-- Even for `FinalState := Unit` and `IsTarget := fun _ => True`, the universal claim
is still false. -/
theorem e2_refutable_even_for_trivial_target :
    ¬ UniversalEvolutionClaim (FinalState := Unit) (fun _ => True) :=
  e2_universal_model_refutable Unit (fun _ => True)

end LTSErrataCollapse.E2
