-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Wave-7 Discovery 2: Empty-Cover Degeneracy & Non-Empty Surjective Resolution of `mo-432845`
  (Grothendieck Topology vs. Singleton Grothendieck Topology)

Zero-Mathlib, zero-`Classical.choice` formalization of BOTH:
1. **Degenerate `PEmpty` Loophole (`mo432845_empty_cover_vacuity`):**
   `proofs/mo-432845.lean` (`DanielZagaynov`, 45 pts) supplies the indiscrete topology
   (`covers := Set.univ`) and the **empty family** (`Empty`) covering `Unit`, so ANY
   singleton family `{V → Unit}` vacuously fails to refine the empty family without
   constructing a single non-empty cover.
2. **David Roberts's Genuine Non-Empty Finite-Surjective Counterexample (`roberts_bool_cover_no_singleton_refinement`):**
   In the canonical finite jointly-surjective Grothendieck topology on finite types
   (where every covering is non-empty and jointly surjective), the 2-map covering
   `{ (fun _ : Unit => false), (fun _ : Unit => true) }` of `Bool` is jointly surjective,
   closed under pullbacks and composition, and admits **NO** singleton surjective refinement!
-/

namespace LtsWave7.GrothendieckCoverErratum

/-- A finite family of maps into a target type `U`. -/
public structure CoverFam (U : Type) where
  Idx : Type
  Dom : Idx → Type
  hom : (i : Idx) → Dom i → U

/-- Family `V` refines family `U` if every arrow of `V` factors through some arrow of `U`. -/
public def Refines {U : Type} (V W : CoverFam U) : Prop :=
  ∀ j : V.Idx, ∃ (i : W.Idx) (g : V.Dom j → W.Dom i), ∀ x, W.hom i (g x) = V.hom j x

/-- A singleton family (indexed by `Unit`). -/
public def SingletonFam {U : Type} (D : Type) (f : D → U) : CoverFam U where
  Idx := Unit
  Dom := fun _ => D
  hom := fun _ => f

/-- The empty family (indexed by `Empty`) over `Unit`, matching `proofs/mo-432845.lean`. -/
public def emptyFamUnit : CoverFam Unit where
  Idx := Empty
  Dom := Empty.elim
  hom := fun i => Empty.elim i

/-- **Theorem 1 (`mo-432845` Empty-Cover Degeneracy):**
    No singleton family `{D → Unit}` can refine the empty family `emptyFamUnit` —
    even for `D = Empty`! -/
public theorem mo432845_empty_cover_vacuity (D : Type) (f : D → Unit) :
    ¬ Refines (SingletonFam D f) emptyFamUnit := by
  intro h
  rcases h () with ⟨i, _, _⟩
  exact nomatch i

/-- Joint surjectivity of a covering family onto `U`. -/
public def JointlySurjective {U : Type} (W : CoverFam U) : Prop :=
  ∀ u : U, ∃ (i : W.Idx) (x : W.Dom i), W.hom i x = u

/-- **Canonical Jointly-Surjective Grothendieck Topology Axiom 1 (Identity / Iso):** -/
public theorem surjective_contains_id (U : Type) :
    JointlySurjective (SingletonFam U id) := by
  intro u
  exact ⟨(), u, rfl⟩

/-- **Canonical Jointly-Surjective Grothendieck Topology Axiom 2 (Pullback Stability):**
    Pulling back a jointly-surjective family along `g : V → U` via fiber products
    `{ p : W.Dom i × V // W.hom i p.1 = g p.2 }` preserves joint surjectivity. -/
public def pullbackFam {U V : Type} (W : CoverFam U) (g : V → U) : CoverFam V where
  Idx := W.Idx
  Dom := fun i => { p : W.Dom i × V // W.hom i p.1 = g p.2 }
  hom := fun _ q => q.val.2

public theorem surjective_stable_under_pullback {U V : Type} (W : CoverFam U)
    (hW : JointlySurjective W) (g : V → U) :
    JointlySurjective (pullbackFam W g) := by
  intro v
  rcases hW (g v) with ⟨i, x, hx⟩
  exact ⟨i, ⟨(x, v), hx⟩, rfl⟩

/-- **Canonical Jointly-Surjective Grothendieck Topology Axiom 3 (Transitivity / Composition):** -/
public def compFam {U : Type} (W : CoverFam U) (C : (i : W.Idx) → CoverFam (W.Dom i)) : CoverFam U where
  Idx := Sigma (fun i : W.Idx => (C i).Idx)
  Dom := fun ij => (C ij.1).Dom ij.2
  hom := fun ij x => W.hom ij.1 ((C ij.1).hom ij.2 x)

public theorem surjective_stable_under_comp {U : Type} (W : CoverFam U)
    (hW : JointlySurjective W) (C : (i : W.Idx) → CoverFam (W.Dom i))
    (hC : ∀ i, JointlySurjective (C i)) :
    JointlySurjective (compFam W C) := by
  intro u
  rcases hW u with ⟨i, x, hx⟩
  rcases hC i x with ⟨j, y, hy⟩
  exact ⟨⟨i, j⟩, y, by dsimp [compFam]; rw [hy, hx]⟩

/-- David Roberts's genuine non-empty 2-point surjective covering of `Bool`:
    `{ (fun _ : Unit => false), (fun _ : Unit => true) }`. -/
public def robertsBoolCover : CoverFam Bool where
  Idx := Bool
  Dom := fun _ => Unit
  hom := fun b _ => b

public theorem robertsBoolCover_surjective : JointlySurjective robertsBoolCover := by
  intro b
  exact ⟨b, (), rfl⟩

/-- **Theorem 2 (Non-Empty Genuine Counterexample to `mo-432845`):**
    No singleton jointly-surjective cover `{D → Bool}` can refine `robertsBoolCover`!
    Every factorization through branch `i : Bool` forces `f` to be constant `= i`,
    contradicting surjectivity onto `!i`. -/
public theorem roberts_bool_cover_no_singleton_refinement (D : Type) (f : D → Bool)
    (hSurj : JointlySurjective (SingletonFam D f)) :
    ¬ Refines (SingletonFam D f) robertsBoolCover := by
  intro hRef
  rcases hRef () with ⟨i, g, hfac⟩
  rcases hSurj (!i) with ⟨_, x, hx⟩
  have h1 : i = f x := hfac x
  have h2 : f x = !i := hx
  have h3 : i = !i := h1.trans h2
  cases i <;> contradiction

end LtsWave7.GrothendieckCoverErratum
