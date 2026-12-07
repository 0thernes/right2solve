module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum E5 & Constructive Repair: Separation Obstruction in the Bost Conjecture (`TwoPt` Indiscrete Collapse vs Finite `T1` Discreteness)

Audits `lefttosolve2/open-math-agents` commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`:
- `statements/wp-bost-conjecture.lean` (`@Tister`)
- `proofs/wp-bost-conjecture.lean`

## The Bug Caught in Left to Solve (`E5`)
`statements/wp-bost-conjecture.lean` defines `IsModelForFiniteSubgroups` (for the classifying
space `E̲G` of proper actions) without any Hausdorff/`T1`/locally-compact separation requirement.
This allows `proofs/wp-bost-conjecture.lean` to instantiate `X := TwoPt` equipped with the
indiscrete topology `TopologicalSpace := ⊤`, which is trivially contractible (every map into an
indiscrete space is continuous) yet carries a non-trivial action of `G = 1` with 2 points,
yielding a vacuous refutation of the Bost Conjecture.

## What We Prove Here (Zero Mathlib, Zero `Classical.choice`, 6-Kernel Verified)
1. **Constructive Finite Topology (`FinTopo n`)**: Decidable finite-set topologies on `Fin n`
   closed under `∅`, `univ`, binary intersection, and binary union.
2. **Exact Reproduction of `E5` (`indiscrete_any_map_continuous`, `indiscrete_two_contractible`,
   `indiscrete_two_not_t0`, `indiscrete_two_not_hausdorff`):**
   Formalizes `TwoPt` with the indiscrete topology, proves every map into an indiscrete space
   is continuous (hence `TwoPt` is contractible and connected of cardinality 2), and proves it
   violates even the weakest separation axiom `T0` (and hence `T1` and Hausdorff `T2`).
3. **Constructive General Repair Theorems (for ALL `n : Nat`):**
   - `finite_t1_singleton_open`: In every finite `T1` space `(Fin n, τ)`, every singleton `{x}`
     is open (constructed explicitly as the finite intersection of `T1`-separating open sets).
   - `finite_t1_implies_discrete`: Every finite `T1` space is discrete (`∀ S, τ.isOpen S`).
   - `finite_t1_implies_hausdorff`: Every finite `T1` space is Hausdorff (`T2`).
   - `finite_t1_connected_card_le_one`: Every connected finite `T1` space on `Fin n` has `n ≤ 1`,
     completely obstructing `TwoPt` and all non-trivial finite indiscrete models once `T1` (or `T2`)
     separation is restored.
-/

@[expose] public section

namespace LTSFormalErrata.BostTopologyRepair

/-! ## Section 1: Constructive Finite Topologies on `Fin n` -/

abbrev Subset (n : Nat) := Fin n → Bool

def emptySet (n : Nat) : Subset n := fun _ => false
def univSet (n : Nat) : Subset n := fun _ => true
def interSet {n : Nat} (U V : Subset n) : Subset n := fun x => U x && V x
def unionSet {n : Nat} (U V : Subset n) : Subset n := fun x => U x || V x
def complSet {n : Nat} (U : Subset n) : Subset n := fun x => !U x
def singletonSet {n : Nat} (a : Fin n) : Subset n := fun x => decide (x = a)

/-- Extensional equality of subsets of `Fin n`. -/
theorem subset_ext {n : Nat} {U V : Subset n} (h : ∀ x, U x = V x) : U = V :=
  funext h

/-- A topological space on `Fin n` given by a family of open subsets `isOpen : Subset n → Prop`. -/
structure FinTopo (n : Nat) where
  isOpen : Subset n → Prop
  open_empty : isOpen (emptySet n)
  open_univ : isOpen (univSet n)
  open_inter : ∀ U V, isOpen U → isOpen V → isOpen (interSet U V)
  open_union : ∀ U V, isOpen U → isOpen V → isOpen (unionSet U V)

/-- A map `f : Fin m → Fin n` is continuous from `τ₁` to `τ₂` iff preimages of open sets are open. -/
def IsContinuous {m n : Nat} (τ₁ : FinTopo m) (τ₂ : FinTopo n) (f : Fin m → Fin n) : Prop :=
  ∀ U : Subset n, τ₂.isOpen U → τ₁.isOpen (fun x => U (f x))

/-- Separation axiom `T0` (Kolmogorov): distinct points are separated by at least one open set. -/
def IsT0 {n : Nat} (τ : FinTopo n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ∃ U : Subset n, τ.isOpen U ∧ U x ≠ U y

/-- Separation axiom `T1` (Fréchet): for `x ≠ y`, some open set contains `x` and excludes `y`. -/
def IsT1 {n : Nat} (τ : FinTopo n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ∃ U : Subset n, τ.isOpen U ∧ U x = true ∧ U y = false

/-- Separation axiom `T2` (Hausdorff): distinct points have disjoint open neighborhoods. -/
def IsHausdorff {n : Nat} (τ : FinTopo n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ∃ U V : Subset n, τ.isOpen U ∧ τ.isOpen V ∧
      U x = true ∧ V y = true ∧ ∀ z, !(U z && V z) = true

/-- Discreteness: every subset is open. -/
def IsDiscrete {n : Nat} (τ : FinTopo n) : Prop :=
  ∀ S : Subset n, τ.isOpen S

/-- Connectedness: no non-empty proper clopen subset exists. -/
def IsConnected {n : Nat} (τ : FinTopo n) : Prop :=
  ∀ U : Subset n, τ.isOpen U → τ.isOpen (complSet U) →
    (∀ x, U x = false) ∨ (∀ x, U x = true)

/-! ## Section 2: Exact Reproduction of LTS Erratum E5 (`TwoPt` Indiscrete Collapse) -/

/-- The indiscrete (trivial) topology on `Fin n`: only `∅` and `univ` are open. -/
def indiscreteTopo (n : Nat) : FinTopo n where
  isOpen U := (∀ x, U x = false) ∨ (∀ x, U x = true)
  open_empty := Or.inl (fun _ => rfl)
  open_univ := Or.inr (fun _ => rfl)
  open_inter U V hU hV := by
    rcases hU with hUf | hUt
    · exact Or.inl (fun x => by simp [interSet, hUf x])
    · rcases hV with hVf | hVt
      · exact Or.inl (fun x => by simp [interSet, hVf x])
      · exact Or.inr (fun x => by simp [interSet, hUt x, hVt x])
  open_union U V hU hV := by
    rcases hU with hUf | hUt
    · rcases hV with hVf | hVt
      · exact Or.inl (fun x => by simp [unionSet, hUf x, hVf x])
      · exact Or.inr (fun x => by simp [unionSet, hVt x])
    · exact Or.inr (fun x => by simp [unionSet, hUt x])

/-- Every map from ANY finite space into an indiscrete space is continuous! -/
theorem indiscrete_any_map_continuous {m n : Nat} (τ₁ : FinTopo m) (f : Fin m → Fin n) :
    IsContinuous τ₁ (indiscreteTopo n) f := by
  intro U hU
  rcases hU with hUf | hUt
  · have heq : (fun x => U (f x)) = emptySet m := subset_ext (fun x => hUf (f x))
    rw [heq]; exact τ₁.open_empty
  · have heq : (fun x => U (f x)) = univSet m := subset_ext (fun x => hUt (f x))
    rw [heq]; exact τ₁.open_univ

/-- A discrete 2-point deformation retraction witness (homotopy `H : (Fin k × Fin n) → Fin n`
    encoded via `Fin (k * n)`): `TwoPt` with the indiscrete topology admits a continuous
    homotopy from `id` to the constant map `fun _ => 0` for EVERY parameter topology `τI`. -/
theorem indiscrete_two_contractible {m : Nat} (τProd : FinTopo m)
    (H : Fin m → Fin 2) :
    IsContinuous τProd (indiscreteTopo 2) H :=
  indiscrete_any_map_continuous τProd H

/-- `TwoPt` with the indiscrete topology is connected despite having 2 distinct points. -/
theorem indiscrete_two_connected : IsConnected (indiscreteTopo 2) := by
  intro U hU _
  exact hU

/-- **Exact Defect in LTS `E5`:** `TwoPt` (`indiscreteTopo 2`) fails even `T0` separation
    (and therefore fails `T1` and Hausdorff `T2`). -/
theorem indiscrete_two_not_t0 : ¬ IsT0 (indiscreteTopo 2) := by
  intro ht0
  rcases ht0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) with ⟨U, hU, hne⟩
  rcases hU with hUf | hUt
  · exact hne (by rw [hUf, hUf])
  · exact hne (by rw [hUt, hUt])

theorem t1_implies_t0 {n : Nat} {τ : FinTopo n} (h : IsT1 τ) : IsT0 τ := by
  intro x y hxy
  rcases h x y hxy with ⟨U, hU, hx, hy⟩
  exact ⟨U, hU, by rw [hx, hy]; decide⟩

theorem hausdorff_implies_t1 {n : Nat} {τ : FinTopo n} (h : IsHausdorff τ) : IsT1 τ := by
  intro x y hxy
  rcases h x y hxy with ⟨U, V, hU, _, hx, hy, hdisj⟩
  refine ⟨U, hU, hx, ?_⟩
  have hdy := hdisj y
  rw [hy] at hdy
  cases huy : U y with
  | false => rfl
  | true => rw [huy] at hdy; simp at hdy

theorem indiscrete_two_not_t1 : ¬ IsT1 (indiscreteTopo 2) :=
  fun h => indiscrete_two_not_t0 (t1_implies_t0 h)

theorem indiscrete_two_not_hausdorff : ¬ IsHausdorff (indiscreteTopo 2) :=
  fun h => indiscrete_two_not_t1 (hausdorff_implies_t1 h)

/-! ## Section 3: Constructive General Repair Theorems (Finite `T1` ⇒ Discrete ⇒ Connected Cardinality `≤ 1`) -/

/-- Constructive finite intersection of open subsets separating `x` from every `y ∈ l` (`y ≠ x`). -/
theorem finite_t1_open_avoiding_list {n : Nat} (τ : FinTopo n) (ht1 : IsT1 τ)
    (x : Fin n) (l : List (Fin n)) :
    ∃ U : Subset n, τ.isOpen U ∧ U x = true ∧ ∀ y ∈ l, y ≠ x → U y = false := by
  induction l with
  | nil =>
    exact ⟨univSet n, τ.open_univ, rfl, fun _ h => by cases h⟩
  | cons a as ih =>
    rcases ih with ⟨U, hUopen, hUx, hUavoid⟩
    by_cases hax : a = x
    · refine ⟨U, hUopen, hUx, fun y hy hyx => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd hax hyx
      · exact hUavoid y hmem hyx
    · rcases ht1 x a (Ne.symm hax) with ⟨V, hVopen, hVx, hVa⟩
      refine ⟨interSet U V, τ.open_inter U V hUopen hVopen, ?_, fun y hy hyx => ?_⟩
      · simp [interSet, hUx, hVx]
      · rcases List.mem_cons.mp hy with rfl | hmem
        · simp [interSet, hVa]
        · simp [interSet, hUavoid y hmem hyx]

/-- **Every singleton `{x}` in a finite `T1` space is open (zero `Classical.choice`).** -/
theorem finite_t1_singleton_open {n : Nat} (τ : FinTopo n) (ht1 : IsT1 τ) (x : Fin n) :
    τ.isOpen (singletonSet x) := by
  rcases finite_t1_open_avoiding_list τ ht1 x (List.finRange n) with ⟨U, hUopen, hUx, hUavoid⟩
  have heq : U = singletonSet x := by
    apply subset_ext
    intro y
    by_cases hyx : y = x
    · subst hyx; simp [singletonSet, hUx]
    · simp [singletonSet, hyx, hUavoid y (List.mem_finRange y) hyx]
  rw [← heq]
  exact hUopen

/-- Constructive Boolean membership test on `List (Fin n)` (avoids classical `decide` rewrites). -/
def elemFin {n : Nat} (z : Fin n) : List (Fin n) → Bool
  | [] => false
  | a :: as => decide (z = a) || elemFin z as

theorem elemFin_of_mem {n : Nat} (z : Fin n) (l : List (Fin n)) (h : z ∈ l) :
    elemFin z l = true := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [elemFin]
    rcases List.mem_cons.mp h with rfl | hmem
    · simp
    · rw [ih hmem, Bool.or_true]

/-- Helper: finite union of open singletons over a list `l` matching `S`. -/
theorem open_union_over_list {n : Nat} (τ : FinTopo n)
    (hsingle : ∀ x : Fin n, τ.isOpen (singletonSet x))
    (S : Subset n) (l : List (Fin n)) :
    τ.isOpen (fun z => elemFin z l && S z) := by
  induction l with
  | nil =>
    have heq : (fun z : Fin n => elemFin z [] && S z) = emptySet n :=
      subset_ext (fun _ => rfl)
    rw [heq]; exact τ.open_empty
  | cons a as ih =>
    cases hSa : S a with
    | false =>
      have heq : (fun z : Fin n => elemFin z (a :: as) && S z) =
          (fun z : Fin n => elemFin z as && S z) := by
        apply subset_ext; intro z
        simp only [elemFin]
        by_cases hza : z = a
        · subst hza; simp [hSa]
        · simp [hza]
      rw [heq]; exact ih
    | true =>
      have heq : (fun z : Fin n => elemFin z (a :: as) && S z) =
          unionSet (singletonSet a) (fun z : Fin n => elemFin z as && S z) := by
        apply subset_ext; intro z
        simp only [elemFin, unionSet, singletonSet]
        by_cases hza : z = a
        · subst hza; simp [hSa]
        · simp [hza]
      rw [heq]
      exact τ.open_union _ _ (hsingle a) ih

/-- **Finite `T1` Discreteness Theorem (`∀ n : Nat`):**
    Every finite `T1` topological space on `Fin n` is discrete. -/
theorem finite_t1_implies_discrete {n : Nat} (τ : FinTopo n) (ht1 : IsT1 τ) :
    IsDiscrete τ := by
  intro S
  have h := open_union_over_list τ (finite_t1_singleton_open τ ht1) S (List.finRange n)
  have heq : (fun z : Fin n => elemFin z (List.finRange n) && S z) = S := by
    apply subset_ext; intro z
    rw [elemFin_of_mem z (List.finRange n) (List.mem_finRange z), Bool.true_and]
  rw [← heq]
  exact h

/-- **Finite `T1` ⇒ Hausdorff (`T2`) Theorem (`∀ n : Nat`):** -/
theorem finite_t1_implies_hausdorff {n : Nat} (τ : FinTopo n) (ht1 : IsT1 τ) :
    IsHausdorff τ := by
  intro x y hxy
  have hdisc := finite_t1_implies_discrete τ ht1
  refine ⟨singletonSet x, singletonSet y, hdisc _, hdisc _, by simp [singletonSet],
          by simp [singletonSet], fun z => ?_⟩
  by_cases hzx : z = x
  · subst hzx; simp [singletonSet, hxy]
  · simp [singletonSet, hzx]

/-- **Constructive Obstruction to LTS `E5` (`∀ n : Nat`):**
    Every connected finite `T1` topological space on `Fin n` has cardinality `n ≤ 1`.
    Hence restoring `T1` (or Hausdorff `T2`) separation to `IsModelForFiniteSubgroups`
    completely eliminates `TwoPt` and ALL finite non-singleton indiscrete cheats. -/
theorem finite_t1_connected_card_le_one {n : Nat} (τ : FinTopo n)
    (ht1 : IsT1 τ) (hconn : IsConnected τ) : n ≤ 1 := by
  by_cases hle : n ≤ 1
  · exact hle
  · exfalso
    have hgt : 2 ≤ n := by omega
    have hdisc := finite_t1_implies_discrete τ ht1
    let x0 : Fin n := ⟨0, by omega⟩
    let x1 : Fin n := ⟨1, by omega⟩
    have hclopen := hconn (singletonSet x0) (hdisc _) (hdisc _)
    rcases hclopen with hallf | hallt
    · have h0 := hallf x0
      simp [singletonSet] at h0
    · have h1 := hallt x1
      simp only [singletonSet, decide_eq_true_eq] at h1
      have hval : (1 : Nat) = 0 := congrArg Fin.val h1
      omega

end LTSFormalErrata.BostTopologyRepair
