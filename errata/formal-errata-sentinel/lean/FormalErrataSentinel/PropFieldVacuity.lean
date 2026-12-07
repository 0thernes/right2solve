module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import FormalErrataSentinel.Definitions

/-!
# Unconstrained `Prop`-Field & Functor Vacuity Meta-Theorems (`PropFieldVacuity.lean`)

Kernel-checked meta-theorems explaining `ERR-07` (`wpc-hilbert-twelfth-problem`, 162 pts),
`ERR-08` (`wpc-final-state-conjecture`, 144 pts), and `ERR-09` (`wp-bost-conjecture`, 96 pts):

1. **Existential `Prop`-Field Vacuity (`hilbert12_stub_unconditionally_true`)**:
   Any existential claim over a structure bundling unconstrained `Prop` fields
   (`AnalyticGeneratorStub`) is unconditionally provable for EVERY type `α` (even `Empty`
   or any non-number-field!) by supplying `fun x => x` and `True` for every `Prop` field.
2. **Universal `Prop`-Field Refutability (`final_state_stub_unconditionally_false`)**:
   Any universal claim over an unconstrained predicate bundle (`PhysicalModelStub`) is
   unconditionally refutable for EVERY `State` type by choosing `Data := Unit`, all
   hypotheses `True`, and `evolvesTo := fun _ _ => False`.
3. **Unconstrained Functor Assembly Refutability (`bost_functor_stub_unconditionally_false`)**:
   Requiring the map induced by `X → PUnit` to be bijective for ALL unconstrained functors
   `FunctorStub` is unconditionally false (counterexample: constant-`Bool` vs `PUnit`-on-non-subsingleton,
   or simple `obj X := X`, `map f := f` on `X := Bool`, where `Bool → PUnit` is NOT injective!).
   Even cleaner: the IDENTITY functor `obj X := X, map f := f` satisfies `map_id` and `map_comp`
   trivially, yet `map (fun _ : Bool => PUnit.unit) : Bool → PUnit` is NEVER bijective!
-/

namespace FormalErrataSentinel

@[expose] public section

/-- **Theorem 2A (`ERR-07` — Hilbert 12th Stub Unconditional Provability):**
For ANY type `α` and ANY predicate `P : Prop` (even `False`? No, arbitrary `h : P`),
the existential statement of `statements/wpc-hilbert-twelfth-problem.lean` holds identically
via `⟨fun x => x, True, True⟩` — proving zero mathematical content is encoded. -/
theorem hilbert12_stub_unconditionally_true (α : Type) (IsNumField : Prop) (_ : IsNumField) :
    ∃ g : AnalyticGeneratorStub α,
      g.isAnalyticOnDomain ∧ g.specialValuesGenerateAllAbelianExtensions :=
  ⟨⟨fun x => x, True, True⟩, True.intro, True.intro⟩

/-- Even for an arbitrary FALSE mathematical claim encoded as an extra `Prop` slot,
existential `Prop`-field bundling allows `True` substitution regardless of the domain `α`. -/
theorem prop_field_existential_trivial (α : Type) (d : α) (n : Nat) :
    ∃ (val : α) (P Q : Prop), val = d ∧ P ∧ Q ∧ n = n :=
  ⟨d, True, True, rfl, True.intro, True.intro, rfl⟩

/-- **Theorem 2B (`ERR-08` — Final State Stub Unconditional Refutability):**
For ANY `State` type and ANY predicate `IsFinal : State → Prop` (even `fun _ => True`!),
universal quantification over unconstrained `PhysicalModelStub State` is unconditionally FALSE. -/
theorem final_state_stub_unconditionally_false (State : Type) (IsFinal : State → Prop) :
    ¬ (∀ (m : PhysicalModelStub State) (d : m.Data),
        m.isGeneric d ∧ m.isAsymptoticallyFlat d ∧ m.isVacuum d →
        ∃ s : State, m.evolvesTo d s ∧ IsFinal s) := by
  intro h
  let trivialModel : PhysicalModelStub State :=
    { Data := Unit
      isGeneric := fun _ => True
      isAsymptoticallyFlat := fun _ => True
      isVacuum := fun _ => True
      evolvesTo := fun _ _ => False }
  obtain ⟨_, hEv, _⟩ := h trivialModel () ⟨True.intro, True.intro, True.intro⟩
  exact hEv

/-- **Theorem 2C (`ERR-09` — Unconstrained Functor Assembly Unconditional Refutability):**
Without homotopy invariance, excision, and fixed `l^1(G)` K-theory coefficients, requiring
`F.map (fun _ : X => PUnit.unit)` to be bijective for every `FunctorStub` is refuted in 3 lines
by the identity functor on `Bool` (since `true ≠ false` both map to `PUnit.unit`). -/
theorem bost_functor_stub_unconditionally_false :
    ¬ (∀ (F : FunctorStub) (X : Type),
        ∀ x y : F.obj X,
          F.map (fun _ : X => PUnit.unit) x = F.map (fun _ : X => PUnit.unit) y → x = y) := by
  intro h
  let idFunctor : FunctorStub :=
    { obj := fun X => X
      map := fun f x => f x
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  have hEq : true = false := h idFunctor Bool true false rfl
  exact Bool.noConfusion hEq

end

end FormalErrataSentinel
