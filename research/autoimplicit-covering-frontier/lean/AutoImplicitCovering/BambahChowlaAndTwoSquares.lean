module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Link 3: Erdős Problem #222 — Constructive Bambah–Chowla Upper Bound & Record Gaps

Completely constructive, zero-Mathlib, zero-`Classical.choice` formalization of:
1. Decidable bounded sum-of-two-squares predicate `isSumTwoSqUpTo` with exact equivalence
   `isSumTwoSqUpTo_iff` whenever `n ≤ bound * bound`.
2. Universal Fermat `4k + 3` obstruction (`n % 4 = 3 → ¬ IsSumTwoSq n`).
3. Universal constructive Bambah–Chowla (1947) gap upper bound proved entirely in `Nat`
   arithmetic (no real analysis, no `Classical.choice`): for EVERY `N : Nat`, taking
   `x = Nat.sqrt N` and `y = Nat.sqrt (N - x * x) + 1`, we obtain `M = x^2 + y^2 > N`,
   `IsSumTwoSq M`, and `(M - N - 1)^4 ≤ 64 * N` (equivalently `M - N ≤ 2√2 · N^{1/4} + 1`).
4. Certified exact record-gap intervals `[a, b]` (endpoints in `S_2`, every strict interior
   integer proved non-representable) through `[1493, 1508]` (gap 15).
-/

@[expose] public section

namespace AutoImplicitCovering.BambahChowlaAndTwoSquares

/-- An integer `n : Nat` is a sum of two squares. -/
def IsSumTwoSq (n : Nat) : Prop :=
  ∃ x y : Nat, x * x + y * y = n

/-- Bounded structurally-recursive search testing `∃ y ≤ k, x^2 + y^2 = n`. -/
def hasYForX (n x : Nat) : Nat → Bool
  | 0 => x * x == n
  | y + 1 => (x * x + (y + 1) * (y + 1) == n) || hasYForX n x y

/-- Bounded structurally-recursive search testing `∃ x ≤ kx, ∃ y ≤ bound, x^2 + y^2 = n`. -/
def hasXY (bound n : Nat) : Nat → Bool
  | 0 => hasYForX n 0 bound
  | x + 1 => hasYForX n (x + 1) bound || hasXY bound n x

/-- Structurally-recursive decidable check for `IsSumTwoSq n` using upper bound `bound` (`n ≤ bound^2`). -/
def isSumTwoSqUpTo (bound n : Nat) : Bool :=
  hasXY bound n bound

private theorem hasYForX_true_iff (n x k : Nat) :
    hasYForX n x k = true ↔ ∃ y : Nat, y ≤ k ∧ x * x + y * y = n := by
  induction k with
  | zero =>
    simp [hasYForX]
  | succ k ih =>
    simp only [hasYForX, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨y, hy, hxy⟩)
      · exact ⟨k + 1, Nat.le_refl _, h⟩
      · exact ⟨y, Nat.le_succ_of_le hy, hxy⟩
    · rintro ⟨y, hy, hxy⟩
      by_cases hEq : y = k + 1
      · left; subst hEq; exact hxy
      · right; exact ⟨y, by omega, hxy⟩

private theorem hasXY_true_iff (bound n k : Nat) :
    hasXY bound n k = true ↔ ∃ x y : Nat, x ≤ k ∧ y ≤ bound ∧ x * x + y * y = n := by
  induction k with
  | zero =>
    simp only [hasXY, hasYForX_true_iff]
    constructor
    · rintro ⟨y, hy, hxy⟩; exact ⟨0, y, Nat.le_refl 0, hy, hxy⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hx0 : x = 0 := by omega
      subst hx0
      exact ⟨y, hy, hxy⟩
  | succ k ih =>
    simp only [hasXY, Bool.or_eq_true, hasYForX_true_iff, ih]
    constructor
    · rintro (⟨y, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩)
      · exact ⟨k + 1, y, Nat.le_refl _, hy, hxy⟩
      · exact ⟨x, y, Nat.le_succ_of_le hx, hy, hxy⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      by_cases hEq : x = k + 1
      · left; subst hEq; exact ⟨y, hy, hxy⟩
      · right; exact ⟨x, y, by omega, hy, hxy⟩

private theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := by omega
    have hmul : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hlt hlt
    have hgt : b * b < (b + 1) * (b + 1) := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    omega

/-- Theorem 3.1 (Constructive Decidability): whenever `n ≤ bound * bound`,
    `isSumTwoSqUpTo bound n = true ↔ IsSumTwoSq n`. -/
theorem isSumTwoSqUpTo_iff (bound n : Nat) (hb : n ≤ bound * bound) :
    isSumTwoSqUpTo bound n = true ↔ IsSumTwoSq n := by
  unfold isSumTwoSqUpTo IsSumTwoSq
  rw [hasXY_true_iff]
  constructor
  · rintro ⟨x, y, _, _, hxy⟩
    exact ⟨x, y, hxy⟩
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y, ?_, ?_, hxy⟩
    · exact le_of_sq_le_sq (by omega)
    · exact le_of_sq_le_sq (by omega)

/-- Theorem 3.2 (Fermat mod-4 Obstruction): No integer `n ≡ 3 (mod 4)` is a sum of two squares. -/
theorem no_sum_two_sq_mod4_eq3 (n : Nat) (hmod : n % 4 = 3) : ¬ IsSumTwoSq n := by
  rintro ⟨x, y, hxy⟩
  have hx : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
    have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [Nat.mul_mod, h]
  have hy : (y * y) % 4 = 0 ∨ (y * y) % 4 = 1 := by
    have h4 : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [Nat.mul_mod, h]
  have hsum : (x * x + y * y) % 4 = ((x * x) % 4 + (y * y) % 4) % 4 := Nat.add_mod _ _ _
  rw [hxy, hmod] at hsum
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

/-- Constructive, zero-`Classical.choice` integer square root `⌊√n⌋`. -/
def isqrt : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let s := isqrt n
    if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s

theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl 0, Nat.zero_lt_one⟩
  | succ n ih =>
    unfold isqrt
    dsimp only
    split
    · rename_i hle
      refine ⟨hle, ?_⟩
      have hgt : (isqrt n + 1) * (isqrt n + 1) < (isqrt n + 1 + 1) * (isqrt n + 1 + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have heq : (isqrt n + 1) * (isqrt n + 1) = n + 1 := by omega
      omega
    · rename_i hgt
      exact ⟨Nat.le_succ_of_le ih.1, by omega⟩

/-- Explicit constructive Bambah–Chowla witness above `N`. -/
def bambahChowlaNext (N : Nat) : Nat :=
  let x := isqrt N
  let y := isqrt (N - x * x) + 1
  x * x + y * y

/-- Theorem 3.3 (Universal Constructive Bambah–Chowla Theorem in `Nat`):
    For EVERY `N : Nat`, `M = bambahChowlaNext N` satisfies:
    (a) `N < M`,
    (b) `IsSumTwoSq M`,
    (c) `(M - N - 1) ^ 4 ≤ 64 * N` (equivalently `M - N ≤ 2√2 · N^{1/4} + 1`). -/
theorem bambah_chowla_universal_bound (N : Nat) :
    N < bambahChowlaNext N ∧
    IsSumTwoSq (bambahChowlaNext N) ∧
    (bambahChowlaNext N - N - 1) ^ 4 ≤ 64 * N := by
  let x := isqrt N
  let r := N - x * x
  let t := isqrt r
  have hx_le : x * x ≤ N := (isqrt_spec N).1
  have hx_lt : N < (x + 1) * (x + 1) := (isqrt_spec N).2
  have ht_le : t * t ≤ r := (isqrt_spec r).1
  have ht_lt : r < (t + 1) * (t + 1) := (isqrt_spec r).2
  have hM_def : bambahChowlaNext N = x * x + (t + 1) * (t + 1) := rfl
  have hr_le_2x : r ≤ 2 * x := by
    have h1 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    omega
  have hN_lt_M : N < x * x + (t + 1) * (t + 1) := by omega
  have hgap_le_2t : x * x + (t + 1) * (t + 1) - N - 1 ≤ 2 * t := by
    have h2 : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
      simp [Nat.mul_add, Nat.add_mul]
      omega
    omega
  let d := x * x + (t + 1) * (t + 1) - N - 1
  have hd2 : d * d ≤ 4 * r := by
    have h1 : d * d ≤ (2 * t) * (2 * t) := Nat.mul_le_mul hgap_le_2t hgap_le_2t
    have h2 : (2 * t) * (2 * t) = 4 * (t * t) := by
      calc (2 * t) * (2 * t) = 2 * (t * (2 * t)) := Nat.mul_assoc 2 t (2 * t)
        _ = 2 * ((2 * t) * t) := by rw [Nat.mul_comm t (2 * t)]
        _ = 2 * (2 * (t * t)) := by rw [Nat.mul_assoc 2 t t]
        _ = (2 * 2) * (t * t) := (Nat.mul_assoc 2 2 (t * t)).symm
        _ = 4 * (t * t) := rfl
    have h3 : 4 * (t * t) ≤ 4 * r := Nat.mul_le_mul_left 4 ht_le
    omega
  have hd2_le_8x : d * d ≤ 8 * x := by omega
  have hd4_le : (d * d) * (d * d) ≤ (8 * x) * (8 * x) := Nat.mul_le_mul hd2_le_8x hd2_le_8x
  have h8x : (8 * x) * (8 * x) = 64 * (x * x) := by
    calc (8 * x) * (8 * x) = 8 * (x * (8 * x)) := Nat.mul_assoc 8 x (8 * x)
      _ = 8 * ((8 * x) * x) := by rw [Nat.mul_comm x (8 * x)]
      _ = 8 * (8 * (x * x)) := by rw [Nat.mul_assoc 8 x x]
      _ = (8 * 8) * (x * x) := (Nat.mul_assoc 8 8 (x * x)).symm
      _ = 64 * (x * x) := rfl
  have h64 : 64 * (x * x) ≤ 64 * N := Nat.mul_le_mul_left 64 hx_le
  have hpow4 : d ^ 4 = (d * d) * (d * d) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  refine ⟨hN_lt_M, ⟨x, t + 1, rfl⟩, ?_⟩
  rw [hM_def]
  change d ^ 4 ≤ 64 * N
  rw [hpow4]
  omega

/-- Decidable check that all integers in `[a + 1, b - 1]` fail to be sums of two squares. -/
def interiorEmptyUpTo (bound a b : Nat) : Bool :=
  (List.range (b - a - 1)).all (fun i => !isSumTwoSqUpTo bound (a + 1 + i))

/-- Exact gap certificate: `a < b`, both `a, b` are sums of two squares, and every `a < m < b` is not. -/
def IsExactGap (a b : Nat) : Prop :=
  a < b ∧ IsSumTwoSq a ∧ IsSumTwoSq b ∧ ∀ m : Nat, a < m → m < b → ¬ IsSumTwoSq m

/-- Soundness bridge from `interiorEmptyUpTo` to `IsExactGap`. -/
theorem isExactGap_of_bool (bound a b : Nat) (hlt : a < b) (hbd : b ≤ bound * bound)
    (ha : isSumTwoSqUpTo bound a = true) (hb : isSumTwoSqUpTo bound b = true)
    (hint : interiorEmptyUpTo bound a b = true) : IsExactGap a b := by
  refine ⟨hlt, (isSumTwoSqUpTo_iff bound a (by omega)).mp ha,
          (isSumTwoSqUpTo_iff bound b hbd).mp hb, ?_⟩
  intro m hm1 hm2 hS2
  have hmem : m - (a + 1) ∈ List.range (b - a - 1) := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp hint (m - (a + 1)) hmem
  have hEq : a + 1 + (m - (a + 1)) = m := by omega
  rw [hEq] at hall
  have htrue : isSumTwoSqUpTo bound m = true := (isSumTwoSqUpTo_iff bound m (by omega)).mpr hS2
  rw [htrue] at hall
  exact Bool.noConfusion hall

/-- Theorem 3.4 (Certified Exact Record Gaps of Sums of Two Squares through Gap 15):
    Verifies all 10 exact consecutive record-gap intervals `[a, b]` up to `[1493, 1508]`. -/
theorem erdos222_record_gaps_certified :
    IsExactGap 0 1 ∧
    IsExactGap 2 4 ∧
    IsExactGap 5 8 ∧
    IsExactGap 20 25 ∧
    IsExactGap 74 80 ∧
    IsExactGap 90 97 ∧
    IsExactGap 185 193 ∧
    IsExactGap 377 386 ∧
    IsExactGap 986 997 ∧
    IsExactGap 1493 1508 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isExactGap_of_bool 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 2 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 5 20 25 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 9 74 80 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 10 90 97 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 14 185 193 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 20 377 386 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 32 986 997 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isExactGap_of_bool 39 1493 1508 (by decide) (by decide) (by decide) (by decide) (by decide)

end AutoImplicitCovering.BambahChowlaAndTwoSquares
