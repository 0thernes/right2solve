-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E8 (`mo-476567`): Unconstrained Subset Vacuity and Sharp Triangulation Threshold

In `lefttosolve2/open-math-agents` (`statements/mo-476567.lean`), the formalization of
MathOverflow 476567 ("Under what conditions do distances from pivot points uniquely identify
a point on a manifold?") quantifies over an arbitrary unconstrained subset `S : Set M`:
```lean
∀ ... (S : Set M) (m : ℕ) (p : Fin m → M),
  Set.InjOn (fun x : M => fun i => dist (p i) x) S → Module.finrank ℝ E + 1 ≤ m
```
Because `S` carries no non-degeneracy, openness, or full-manifold constraint (and `[MetricSpace M]`
is uncoupled from `[IsRiemannianManifold]`), `S = ∅` and `S = {x₀}` satisfy `InjOn` vacuously
with `m = 0 < n + 1` pivots in every dimension `n`, and even the nonempty open half-line
`U = {x > 0}` admits an injective distance map with `m = 1 < 1 + 1` pivot (`proofs/mo-476567.lean`
exploits `Set.Ici 0` with `m = 1` in 6 lines).

This zero-Mathlib module formally establishes:
1. `e8_empty_subset_vacuous_zero_pivots`: `S = ∅` yields `m = 0` injective pivots for every `n`.
2. `e8_singleton_vacuous_zero_pivots`: `S = {x₀}` yields `m = 0` injective pivots for every `n`.
3. `e8_open_halfline_one_pivot_injective`: on the nonempty open ray `{x : Int | 0 < x}`,
   `m = 1` pivot (`p 0 = 0`) is strictly injective, refuting `n + 1 ≤ m` even on open subsets.
4. `e8_global_1d_one_pivot_fails`: globally on `Int` (`n = 1`), NO single pivot `p : Int`
   achieves injectivity (`sqDist1 p (p + 1) = sqDist1 p (p - 1)` with `p + 1 ≠ p - 1`).
5. `e8_global_nd_n_plus_one_pivots_injective`: positive repair in arbitrary dimension `n : Nat` —
   globally on `Fin n → Int`, the `n + 1` affinely independent pivots `0, e₁, ..., eₙ`
   uniquely determine every point `x : Fin n → Int` via exact squared-distance polarization.
-/

@[expose] public section

namespace LTSErrataCollapse.E8

/-- Squared Euclidean distance on `Fin n → Int`, computed constructively without reals. -/
def sqDistAux : (n : Nat) → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | k + 1, x, y =>
      let d := x ⟨k, Nat.lt_succ_self k⟩ - y ⟨k, Nat.lt_succ_self k⟩
      sqDistAux k (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + d * d

/-- Squared Euclidean distance on `ℤⁿ`. -/
def sqDist {n : Nat} (x y : Fin n → Int) : Int :=
  sqDistAux n x y

/-- Distance vector from `m` pivots `p : Fin m → (Fin n → Int)`. -/
def distVec {n m : Nat} (p : Fin m → (Fin n → Int)) (x : Fin n → Int) : Fin m → Int :=
  fun i => sqDist (p i) x

/-- Injectivity of a map on a subset `S : α → Prop`. -/
def InjOn {α β : Type} (f : α → β) (S : α → Prop) : Prop :=
  ∀ x y, S x → S y → f x = f y → x = y

/-- Standard basis vector `e_j : Fin n → Int` (`1` at `j`, `0` elsewhere). -/
def basisVec (n : Nat) (j : Fin n) : Fin n → Int :=
  fun i => if i = j then 1 else 0

/-- Zero vector `0 : Fin n → Int`. -/
def zeroVec (n : Nat) : Fin n → Int :=
  fun _ => 0

/-- Canonical `n + 1` affinely independent pivots `0, e₀, ..., e_{n-1}` in `ℤⁿ`. -/
def simplexPivots (n : Nat) : Fin (n + 1) → (Fin n → Int)
  | ⟨0, _⟩ => zeroVec n
  | ⟨k + 1, h⟩ => basisVec n ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- **Erratum E8 (Part 1):** For EVERY dimension `n`, the empty subset `S = ∅` admits
`m = 0 < n + 1` pivots whose distance map is vacuously injective. -/
theorem e8_empty_subset_vacuous_zero_pivots (n : Nat) :
    ∃ (S : (Fin n → Int) → Prop) (p : Fin 0 → (Fin n → Int)),
      InjOn (distVec p) S ∧ ¬ (n + 1 ≤ 0) := by
  refine ⟨fun _ => False, (fun i => nomatch i), ?_, by omega⟩
  intro x _ hx
  exact False.elim hx

/-- **Erratum E8 (Part 2):** For EVERY dimension `n`, any singleton subset `S = {0}` is
nonempty yet still admits `m = 0 < n + 1` pivots with injective distance map. -/
theorem e8_singleton_vacuous_zero_pivots (n : Nat) :
    ∃ (S : (Fin n → Int) → Prop) (p : Fin 0 → (Fin n → Int)),
      (∃ x, S x) ∧ InjOn (distVec p) S ∧ ¬ (n + 1 ≤ 0) := by
  refine ⟨fun x => x = zeroVec n, (fun i => nomatch i), ⟨zeroVec n, rfl⟩, ?_, by omega⟩
  intro x y hx hy _
  exact hx.trans hy.symm

/-- **Erratum E8 (Part 3):** Even restricting to the infinite open positive ray `{x : Int | 0 < x}`
in dimension `n = 1`, `m = 1` pivot at `0` yields a strictly injective squared-distance map,
refuting `1 + 1 ≤ m` on nonempty open subsets. -/
theorem e8_open_halfline_one_pivot_injective :
    let S : (Fin 1 → Int) → Prop := fun x => 0 < x ⟨0, Nat.zero_lt_one⟩
    let p : Fin 1 → (Fin 1 → Int) := fun _ => zeroVec 1
    (∃ x y, S x ∧ S y ∧ x ≠ y) ∧ InjOn (distVec p) S ∧ ¬ (1 + 1 ≤ 1) := by
  refine ⟨?_, ?_, by omega⟩
  · refine ⟨fun _ => 1, fun _ => 2, by decide, by decide, ?_⟩
    intro h
    have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
    omega
  · intro x y hx hy hEq
    have h0 := congrFun hEq ⟨0, Nat.zero_lt_one⟩
    simp only [distVec, sqDist, sqDistAux, zeroVec] at h0
    have hsq : x ⟨0, Nat.zero_lt_one⟩ * x ⟨0, Nat.zero_lt_one⟩ =
               y ⟨0, Nat.zero_lt_one⟩ * y ⟨0, Nat.zero_lt_one⟩ := by
      have : (0 - x ⟨0, Nat.zero_lt_one⟩) * (0 - x ⟨0, Nat.zero_lt_one⟩) =
             (0 - y ⟨0, Nat.zero_lt_one⟩) * (0 - y ⟨0, Nat.zero_lt_one⟩) := by
        omega
      have hx' : (0 - x ⟨0, Nat.zero_lt_one⟩) * (0 - x ⟨0, Nat.zero_lt_one⟩) =
                 x ⟨0, Nat.zero_lt_one⟩ * x ⟨0, Nat.zero_lt_one⟩ := by
        rw [Int.zero_sub, Int.neg_mul_neg]
      have hy' : (0 - y ⟨0, Nat.zero_lt_one⟩) * (0 - y ⟨0, Nat.zero_lt_one⟩) =
                 y ⟨0, Nat.zero_lt_one⟩ * y ⟨0, Nat.zero_lt_one⟩ := by
        rw [Int.zero_sub, Int.neg_mul_neg]
      omega
    have hdiff : (x ⟨0, Nat.zero_lt_one⟩ - y ⟨0, Nat.zero_lt_one⟩) *
                 (x ⟨0, Nat.zero_lt_one⟩ + y ⟨0, Nat.zero_lt_one⟩) = 0 := by
      have h1 : (x ⟨0, Nat.zero_lt_one⟩ - y ⟨0, Nat.zero_lt_one⟩) *
                (x ⟨0, Nat.zero_lt_one⟩ + y ⟨0, Nat.zero_lt_one⟩) =
                x ⟨0, Nat.zero_lt_one⟩ * x ⟨0, Nat.zero_lt_one⟩ -
                y ⟨0, Nat.zero_lt_one⟩ * y ⟨0, Nat.zero_lt_one⟩ := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (y _) (x _)]
        omega
      omega
    have hsum_pos : 0 < x ⟨0, Nat.zero_lt_one⟩ + y ⟨0, Nat.zero_lt_one⟩ := by omega
    have hsub_zero : x ⟨0, Nat.zero_lt_one⟩ - y ⟨0, Nat.zero_lt_one⟩ = 0 := by
      rcases Int.mul_eq_zero.mp hdiff with hL | hR
      · exact hL
      · omega
    funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi
    omega

/-- **Erratum E8 (Positive Lower Bound, `n = 1` Global):** Globally on all of `ℤ¹` (`S = univ`),
NO single pivot `p : Fin 1 → (Fin 1 → Int)` can be injective: `p(0) + 1` and `p(0) - 1`
always collide at squared distance `1`. -/
theorem e8_global_1d_one_pivot_fails (p : Fin 1 → (Fin 1 → Int)) :
    ¬ InjOn (distVec p) (fun _ => True) := by
  intro hinj
  let c : Int := p ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  let x : Fin 1 → Int := fun _ => c + 1
  let y : Fin 1 → Int := fun _ => c - 1
  have heq : distVec p x = distVec p y := by
    funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi
    simp only [distVec, sqDist, sqDistAux, x, y, c]
    have h1 : p ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ - (p ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ + 1) = -1 := by omega
    have h2 : p ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ - (p ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ - 1) = 1 := by omega
    rw [h1, h2]
    decide
  have hxy := hinj x y trivial trivial heq
  have h0 := congrFun hxy ⟨0, Nat.zero_lt_one⟩
  simp only [x, y] at h0
  omega

/-- Auxiliary polarization lemma for `sqDistAux`: difference between `sqDistAux k 0 x`
and `sqDistAux k e_j x` isolates `2 * x_j - 1` whenever `j < k`, and vanishes when `j ≥ k`. -/
private theorem sqDistAux_zero_sub_basis :
    ∀ (k : Nat) (x : Fin k → Int) (j : Nat),
      sqDistAux k (fun _ => 0) x -
      sqDistAux k (fun i => if i.val = j then 1 else 0) x =
      if h : j < k then 2 * x ⟨j, h⟩ - 1 else 0
  | 0, _, _ => by
      simp [sqDistAux]
  | k + 1, x, j => by
      simp only [sqDistAux]
      have ih := sqDistAux_zero_sub_basis k (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) j
      by_cases hj : j = k
      · subst hj
        have hlt : ¬ (j < j) := Nat.lt_irrefl j
        have hltS : j < j + 1 := Nat.lt_succ_self j
        simp only [hlt, ↓reduceDIte] at ih
        simp only [hltS, ↓reduceDIte, ↓reduceIte]
        have hd1 : (0 - x ⟨j, hltS⟩) * (0 - x ⟨j, hltS⟩) = x ⟨j, hltS⟩ * x ⟨j, hltS⟩ := by
          rw [Int.zero_sub, Int.neg_mul_neg]
        have hd2 : (1 - x ⟨j, hltS⟩) * (1 - x ⟨j, hltS⟩) =
                   1 - 2 * x ⟨j, hltS⟩ + x ⟨j, hltS⟩ * x ⟨j, hltS⟩ := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
          omega
        omega
      · simp only [Ne.symm hj, ↓reduceIte]
        by_cases hlt : j < k
        · have hltS : j < k + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, ↓reduceDIte] at ih
          simp only [hltS, ↓reduceDIte]
          omega
        · have hltS : ¬ (j < k + 1) := by omega
          simp only [hlt, ↓reduceDIte] at ih
          simp only [hltS, ↓reduceDIte]
          omega

/-- Exact polarization identity in `ℤⁿ`: for every `x : Fin n → Int` and coordinate `j : Fin n`,
`sqDist 0 x - sqDist e_j x = 2 * x j - 1`. -/
theorem sqDist_polarization (n : Nat) (x : Fin n → Int) (j : Fin n) :
    sqDist (zeroVec n) x - sqDist (basisVec n j) x = 2 * x j - 1 := by
  unfold sqDist zeroVec basisVec
  have h := sqDistAux_zero_sub_basis n x j.val
  have heq : (fun i : Fin n => if i = j then (1 : Int) else 0) =
             (fun i : Fin n => if i.val = j.val then (1 : Int) else 0) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
      simp [hij, hv]
  rw [heq, h]
  simp [j.isLt]

/-- **Erratum E8 (Positive Repair — Arbitrary Dimension `n`):** Globally on all of `ℤⁿ`,
the `n + 1` simplex pivots `0, e₀, ..., e_{n-1}` uniquely identify every point `x : Fin n → Int`. -/
theorem e8_global_nd_n_plus_one_pivots_injective (n : Nat) :
    InjOn (distVec (simplexPivots n)) (fun _ => True) := by
  intro x y _ _ hEq
  funext j
  have h0 : sqDist (zeroVec n) x = sqDist (zeroVec n) y :=
    congrFun hEq ⟨0, Nat.zero_lt_succ n⟩
  have hj : sqDist (basisVec n j) x = sqDist (basisVec n j) y :=
    congrFun hEq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have px := sqDist_polarization n x j
  have py := sqDist_polarization n y j
  omega

/-- Combined headline theorem for Erratum E8 (`mo-476567`): unconstrained `S` collapses to `m = 0`
and even open rays admit `m = 1 < 2`, whereas globally on `ℤ¹` `m = 1` always fails and globally
on `ℤⁿ` `n + 1` simplex pivots always suffice. -/
theorem e8_pivot_triangulation_erratum_and_repair :
    (∀ n, ∃ (S : (Fin n → Int) → Prop) (p : Fin 0 → (Fin n → Int)),
      InjOn (distVec p) S ∧ ¬ (n + 1 ≤ 0)) ∧
    (∀ p : Fin 1 → (Fin 1 → Int), ¬ InjOn (distVec p) (fun _ => True)) ∧
    (∀ n, InjOn (distVec (simplexPivots n)) (fun _ => True)) :=
  ⟨e8_empty_subset_vacuous_zero_pivots,
   e8_global_1d_one_pivot_fails,
   e8_global_nd_n_plus_one_pivots_injective⟩

end LTSErrataCollapse.E8
