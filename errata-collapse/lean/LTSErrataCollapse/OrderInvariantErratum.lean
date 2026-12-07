-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse.FOLanguage

/-!
# Erratum E6: Lean 4 Typeclass Instance Shadowing (`opg-order-invariant-queries`)

Audits `statements/opg-order-invariant-queries.lean` line 45 and
`proofs/opg-order-invariant-queries.lean` lines 16-18 at commit `c9fb3b6d83a4`.

In LTS's statement file, ordered graph semantics interprets `.less` as:
```lean
| .less, xs => letI := order; xs 0 < xs 1
```
Because `xs 0` and `xs 1` have type `Fin n`, Lean's global `Fin.instLT` resolves `<`
to standard `Fin.lt` (ignoring the local `letI := order` completely!). Consequently:
1. **Universal Shadowing Collapse:** Under LTS's buggy semantics, *every* sentence `φ`
   in the ordered language satisfies `IsOrderInvariantBuggy φ` by `rfl`!
2. **Refutation of LTS's Witness under Repaired Semantics:** LTS's disproof witness
   `phi_LTS := ∃ x, ∃ y, x < y ∧ color 0 x` is **NOT** order-invariant under the
   repaired semantics `ord.lt` (proved on `Fin 2` via `stdSLO 2` vs `revSLO 2`).
3. **Non-Collapse of `phi_LTS`:** `phi_LTS` cannot be expressed by ANY unordered FO
   sentence on `Fin 2` under `stdSLO 2` — explaining why LTS's false disproof went
   through once `IsOrderInvariant` was bypassed by `rfl`.
-/

@[expose] public section

namespace LTSErrataCollapse.E6

open LTSErrataCollapse.FO

/-- Exact mirror of LTS's buggy shadowed semantics where `letI := order; x < y`
ignores `ord` and always evaluates `<` using `stdSLO m` (`Fin.lt`). -/
def BuggyEval {c m : Nat} (L : Coloring c m) (_ord : SLO m) (φ : OrderedSentence c) : Prop :=
  OrderedSentence.eval L (stdSLO m) φ

/-- LTS's buggy order-invariance predicate under shadowed `BuggyEval`. -/
def IsOrderInvariantBuggy (c : Nat) (φ : OrderedSentence c) : Prop :=
  ∀ (m : Nat) (L : Coloring c m) (o₁ o₂ : SLO m),
    BuggyEval L o₁ φ ↔ BuggyEval L o₂ φ

/-- Exact Lean 4 reproduction of LTS's `letI` shadowing collapse on `Fin m`:
defining a local `LT (Fin m)` via `letI` does NOT override `Fin.instLT` inside `x < y`
when `Fin.lt` is already synthesized, or equivalently `BuggyEval` is independent of `ord`. -/
theorem e6_universal_shadowing_collapse (c : Nat) (φ : OrderedSentence c) :
    IsOrderInvariantBuggy c φ := by
  intro m L o₁ o₂
  rfl

/-- Minimal zero-Mathlib mirror of Mathlib's `LinearOrder α → Preorder α → LT α`
class hierarchy: a compound order class extending `LT` whose derived `LT` projection is
out-prioritized by Lean's direct global `Fin.instLT` during `letI` synthesis! -/
class CompoundPreorder (α : Type) extends LT α
class CompoundLinearOrder (α : Type) extends CompoundPreorder α

@[instance_reducible] def revCompoundOrder (n : Nat) : CompoundLinearOrder (Fin n) :=
  { lt := fun a b => b.val < a.val }

/-- Direct Lean 4.35.0 kernel proof of LTS's exact `letI` shadowing bug:
even after `letI : CompoundLinearOrder (Fin 2) := revCompoundOrder 2` (which defines
`1 < 0`), writing `(0 : Fin 2) < (1 : Fin 2)` STILL synthesizes global `Fin.instLT`
and evaluates to `True` (ignoring `revCompoundOrder`)! -/
theorem e6_lean4_letI_shadowing_demo :
    (letI : CompoundLinearOrder (Fin 2) := revCompoundOrder 2; (0 : Fin 2) < (1 : Fin 2)) ↔ True := by
  constructor
  · intro _; trivial
  · intro _; exact Nat.zero_lt_one

/-- LTS's exact witness sentence from `proofs/opg-order-invariant-queries.lean`:
`φ_LTS := ∃ x, ∃ y, x < y ∧ color 0 x`.
In de Bruijn indices: outer `ex` binds `x` (index `1` under inner `ex`), inner `ex`
binds `y` (index `0`). -/
def phiLTS : OrderedSentence 1 :=
  .ex (.ex (OrderedFormula.and
    (.lt ⟨1, by omega⟩ ⟨0, by omega⟩)
    (.col ⟨0, by omega⟩ ⟨1, by omega⟩)))

/-- Two-vertex 1-coloring where only vertex `0` has color `0` (`labels₀` in LTS). -/
def labels0 : Coloring 1 2 := fun _ v => decide (v.val = 0)

/-- Two-vertex 1-coloring where only vertex `1` has color `0` (`labels₁` in LTS). -/
def labels1 : Coloring 1 2 := fun _ v => decide (v.val = 1)

/-- Under the standard order `0 < 1`, `phiLTS` holds on `(Fin 2, labels0)` via `x = 0, y = 1`. -/
theorem phiLTS_holds_std_labels0 :
    OrderedSentence.eval labels0 (stdSLO 2) phiLTS := by
  rw [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]
  decide

/-- Under the reversed order `1 < 0`, `phiLTS` FAILS on `(Fin 2, labels0)` because
vertex `0` is now the maximum element (no `y` satisfies `0 <_{rev} y`). -/
theorem phiLTS_fails_rev_labels0 :
    ¬ OrderedSentence.eval labels0 (revSLO 2) phiLTS := by
  rw [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]
  decide

/-- Under the standard order `0 < 1`, `phiLTS` FAILS on `(Fin 2, labels1)`. -/
theorem phiLTS_fails_std_labels1 :
    ¬ OrderedSentence.eval labels1 (stdSLO 2) phiLTS := by
  rw [OrderedSentence.eval, OrderedFormula.eval_iff_evalBool]
  decide

/-- **Erratum E6 (Refutation of LTS's Witness):** Under the repaired semantics `ord.lt`,
LTS's witness `phiLTS` is **NOT** order-invariant (contrasting with LTS's buggy `rfl` proof!). -/
theorem e6_phiLTS_not_order_invariant : ¬ IsOrderInvariant 1 phiLTS := by
  intro hinv
  have hiff := hinv 2 labels0 (stdSLO 2) (revSLO 2)
  exact phiLTS_fails_rev_labels0 (hiff.mp phiLTS_holds_std_labels0)

/-- Swap permutation on `Fin 2`. -/
private def swap2 (x : Fin 2) : Fin 2 :=
  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem swap2_invol (x : Fin 2) : swap2 (swap2 x) = x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl

private theorem swap2_colors (i : Fin 1) (x : Fin 2) :
    labels1 i (swap2 x) = labels0 i x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl

/-- **Separation Theorem E6.2:** `phiLTS` has NO equivalent unordered sentence `ψ`
even on `Fin 2` with `stdSLO 2` (since `(Fin 2, labels0)` and `(Fin 2, labels1)` are
color-isomorphic via `swap2`). -/
theorem e6_phiLTS_not_unordered_definable :
    ¬ ∃ ψ : UnorderedSentence 1,
        ∀ L : Coloring 1 2,
          OrderedSentence.eval L (stdSLO 2) phiLTS ↔ UnorderedSentence.eval L ψ := by
  intro ⟨ψ, hψ⟩
  have h0 : UnorderedSentence.eval labels0 ψ := (hψ labels0).mp phiLTS_holds_std_labels0
  have h1 : UnorderedSentence.eval labels1 ψ :=
    (UnorderedSentence.eval_perm labels0 labels1 swap2 swap2 swap2_invol swap2_invol swap2_colors ψ).mp h0
  exact phiLTS_fails_std_labels1 ((hψ labels1).mpr h1)

end LTSErrataCollapse.E6
