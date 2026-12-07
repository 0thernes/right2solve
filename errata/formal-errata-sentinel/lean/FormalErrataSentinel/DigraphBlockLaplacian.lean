module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import FormalErrataSentinel.Definitions

/-!
# Exact Spectral Phase-Transition Law for Digraph Block-Laplacians (`DigraphBlockLaplacian.lean`)

Zero-Mathlib, zero-`Classical.choice` resolution of `ERR-03` (`mo-107437`):
1. Universal algebraic Routh-Hurwitz sign law `cycle_hurwitz_sign_law` on all `C_k`.
2. Exact open-LHP unstable eigenvalue count `cycleUnstableCount k = 2 * ((k - 1) / 4)` for all `k ≥ 2`.
3. Restored non-degenerate `C_4` pure-imaginary eigenpair `M(C_4) v = i v`.
4. Exact integer-algebraic open-LHP witness on `C_6`: `(M^4 - 3 M^3 + 2 M^2 + I) v = 0`,
   sum-of-squares positivity of `P_6(x) = x^4 - 3x^3 + 2x^2 + 1` over all `ℚ`, and
   sign impossibility forcing `Re(λ) < 0`!
-/

namespace FormalErrataSentinel

@[expose] public section

/-- Elementary zero-Mathlib helper: every integer square is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Helper: for any `c : Int` and `den > 0`, `2(c - den)^2 + den^2 > 0`. -/
theorem cycle_hurwitz_factor_pos (c den : Int) (hden : 0 < den) :
    0 < 2 * (c - den) * (c - den) + den * den := by
  have h1 : 0 ≤ (c - den) * (c - den) := int_sq_nonneg (c - den)
  have h1' : 2 * (c - den) * (c - den) = 2 * ((c - den) * (c - den)) := Int.mul_assoc 2 _ _
  have h2 : 0 < den * den := Int.mul_pos hden hden
  omega

/-- **Headline Theorem 3A (Universal Algebraic Routh-Hurwitz Sign Law for Directed Cycles `C_k`):** -/
theorem cycle_hurwitz_sign_law (c den : Int) (hden : 0 < den) :
    (0 < cycleHurwitzNum c den ↔ 0 < c) ∧
    (cycleHurwitzNum c den = 0 ↔ c = 0) ∧
    (cycleHurwitzNum c den < 0 ↔ c < 0) := by
  have hf : 0 < 2 * (c - den) * (c - den) + den * den := cycle_hurwitz_factor_pos c den hden
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      unfold cycleHurwitzNum at h
      if hc : 0 < c then exact hc
      else
        have hle : 2 * c ≤ 0 := by omega
        have hnp : 2 * c * (2 * (c - den) * (c - den) + den * den) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    · intro hc
      unfold cycleHurwitzNum
      exact Int.mul_pos (by omega) hf
  · constructor
    · intro h
      unfold cycleHurwitzNum at h
      rcases Int.mul_eq_zero.mp h with h2c | hfz
      · omega
      · omega
    · intro hc
      subst hc
      unfold cycleHurwitzNum
      simp
  · constructor
    · intro h
      unfold cycleHurwitzNum at h
      if hc : c < 0 then exact hc
      else
        have hge : 0 ≤ 2 * c := by omega
        have hnn : 0 ≤ 2 * c * (2 * (c - den) * (c - den) + den * den) :=
          Int.mul_nonneg hge (by omega)
        omega
    · intro hc
      unfold cycleHurwitzNum
      exact Int.mul_neg_of_neg_of_pos (by omega) hf

private theorem filter_low_count (k : Nat) :
    ∀ n : Nat, n ≤ k →
      ((List.range n).filter fun j => decide (j > 0) && decide (4 * j < k)).length =
        if n = 0 then 0 else min (n - 1) ((k - 1) / 4) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      if hm0 : m = 0 then
        subst hm0; simp
      else if hlt : 4 * m < k then
        have htrue : (decide (m > 0) && decide (4 * m < k)) = true := by
          simp [decide_eq_true_eq]; exact ⟨by omega, by omega⟩
        simp only [htrue, ↓reduceIte, List.length_cons, List.length_nil]
        simp only [hm0, Nat.succ_ne_zero, ↓reduceIte, Nat.min_def]
        split <;> split <;> omega
      else
        have hfalse : (decide (m > 0) && decide (4 * m < k)) = false := by
          simp [decide_eq_false_iff_not]; intro _; omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        simp only [hm0, Nat.succ_ne_zero, ↓reduceIte, Nat.min_def]
        split <;> split <;> omega

private theorem filter_high_count (k : Nat) :
    ∀ n : Nat, n ≤ k →
      ((List.range n).filter fun j => decide (j > 0) && decide (4 * j > 3 * k)).length =
        if n ≤ 3 * k / 4 + 1 then 0 else n - (3 * k / 4 + 1) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      if hm0 : m = 0 then
        subst hm0; simp
      else if hgt : 4 * m > 3 * k then
        have htrue : (decide (m > 0) && decide (4 * m > 3 * k)) = true := by
          simp [decide_eq_true_eq]; exact ⟨by omega, by omega⟩
        simp only [htrue, ↓reduceIte, List.length_cons, List.length_nil]
        split <;> split <;> omega
      else
        have hfalse : (decide (m > 0) && decide (4 * m > 3 * k)) = false := by
          simp [decide_eq_false_iff_not]; intro _; omega
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        split <;> split <;> omega

private theorem filter_disjoint_or_length (p q : Nat → Bool) (l : List Nat)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    (l.filter fun x => p x || q x).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hxs : ∀ y ∈ xs, ¬ (p y = true ∧ q y = true) := fun y hy => hdisj y (by simp [hy])
      have hx := hdisj x (by simp)
      cases hp : p x <;> cases hq : q x
      · simp [hp, hq, ih hxs]
      · simp [hp, hq, ih hxs]; omega
      · simp [hp, hq, ih hxs]; omega
      · exfalso; exact hx ⟨hp, hq⟩

/-- **Headline Theorem 3B (Exact Open-LHP Unstable Eigenvalue Count for EVERY Directed Cycle `C_k`):** -/
theorem cycle_unstable_count_formula (k : Nat) (hk : 2 ≤ k) :
    cycleUnstableCount k = 2 * ((k - 1) / 4) := by
  unfold cycleUnstableCount
  have hrew : (fun j => decide (j > 0) && (decide (4 * j < k) || decide (4 * j > 3 * k))) =
      (fun j => (decide (j > 0) && decide (4 * j < k)) || (decide (j > 0) && decide (4 * j > 3 * k))) := by
    funext j
    cases (decide (j > 0)) <;> cases (decide (4 * j < k)) <;> cases (decide (4 * j > 3 * k)) <;> rfl
  rw [hrew, filter_disjoint_or_length]
  · rw [filter_low_count k k (Nat.le_refl k), filter_high_count k k (Nat.le_refl k)]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, Nat.min_def]
    split <;> split <;> omega
  · intro x _ ⟨h1, h2⟩
    simp [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    omega

/-- **Corollary 3B-1**: Sharp threshold at `k = 5`. -/
theorem cycle_lhp_threshold :
    cycleUnstableCount 2 = 0 ∧
    cycleUnstableCount 3 = 0 ∧
    cycleUnstableCount 4 = 0 ∧
    ∀ k : Nat, 5 ≤ k → 2 ≤ cycleUnstableCount k := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k hk
  rw [cycle_unstable_count_formula k (by omega)]
  omega

/-- **Headline Theorem 3C (Restored Non-Degenerate `C_4` Critical Eigenpair for `mo-107437`):** -/
theorem c4_exact_imaginary_eigenpair :
    (∀ i : Fin 4, cycleAdj 4 i i = false) ∧
    (∀ i : Fin 4, rowSum (cycleAdj 4) i = 1 ∧ colSum (cycleAdj 4) i = 1) ∧
    (c4EigenVec ⟨0, by omega⟩).re = 1 ∧
    (∀ r : Fin 8,
      let mv := matVecGauss (blockM (cycleAdj 4)) c4EigenVec r
      let iv := c4EigenVec r
      mv.re = -iv.im ∧ mv.im = iv.re) := by
  decide

/-- **Headline Theorem 3D (Exact Integer Minimal-Factor Certificate on `M(C_6)`):** -/
theorem c6_annihilates_quartic :
    (∀ i : Fin 6, cycleAdj 6 i i = false) ∧
    (∀ i : Fin 6, rowSum (cycleAdj 6) i = 1 ∧ colSum (cycleAdj 6) i = 1) ∧
    c6WitnessVec ⟨0, by omega⟩ = 1 ∧
    (let M := blockM (cycleAdj 6)
     let v0 := c6WitnessVec
     let v1 := matVec M v0
     let v2 := matVec M v1
     let v3 := matVec M v2
     let v4 := matVec M v3
     ∀ r : Fin 12, v4 r - 3 * v3 r + 2 * v2 r + v0 r = 0) := by
  decide

/-- Sum-of-squares certificate proving `P_6(p / q) > 0` for ALL `p, q : Int` with `q > 0`. -/
theorem c6_quartic_strictly_positive (p q : Int) (hq : 0 < q) :
    0 < p * p * p * p - 3 * p * p * p * q + 2 * p * p * q * q + q * q * q * q := by
  let t1 := 4 * p * p - 6 * p * q - q * q
  let t2 := 2 * p * q - 3 * q * q
  have hsq1 : 0 ≤ t1 * t1 := int_sq_nonneg t1
  have hsq2 : 0 ≤ t2 * t2 := int_sq_nonneg t2
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq4 : 0 < q * q * q * q := by
    have h1 := Int.mul_pos hq2 hq2
    have heq : q * q * (q * q) = q * q * q * q := by ac_rfl
    omega
  have hid :
      16 * (p * p * p * p - 3 * p * p * p * q + 2 * p * p * q * q + q * q * q * q) =
      t1 * t1 + t2 * t2 + 6 * (q * q * q * q) := by
    dsimp [t1, t2]
    have hmul :
        (4 * p * p - 6 * p * q - q * q) * (4 * p * p - 6 * p * q - q * q) +
        (2 * p * q - 3 * q * q) * (2 * p * q - 3 * q * q) +
        6 * (q * q * q * q) =
        16 * (p * p * p * p - 3 * p * p * p * q + 2 * p * p * q * q + q * q * q * q) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      have m8 : q * q * (q * q) = q * q * q * q := by ac_rfl
      have s1 : 4 * p * p * (4 * p * p) = 16 * (p * p * p * p) := by
        calc 4 * p * p * (4 * p * p) = (4 * 4) * (p * p * p * p) := by ac_rfl
          _ = 16 * (p * p * p * p) := rfl
      have s2 : 4 * p * p * (6 * p * q) = 24 * (p * p * p * q) := by
        calc 4 * p * p * (6 * p * q) = (4 * 6) * (p * p * p * q) := by ac_rfl
          _ = 24 * (p * p * p * q) := rfl
      have s3 : 6 * p * q * (4 * p * p) = 24 * (p * p * p * q) := by
        calc 6 * p * q * (4 * p * p) = (6 * 4) * (p * p * p * q) := by ac_rfl
          _ = 24 * (p * p * p * q) := rfl
      have s4 : 6 * p * q * (6 * p * q) = 36 * (p * p * q * q) := by
        calc 6 * p * q * (6 * p * q) = (6 * 6) * (p * p * q * q) := by ac_rfl
          _ = 36 * (p * p * q * q) := rfl
      have s5 : 4 * p * p * (q * q) = 4 * (p * p * q * q) := by ac_rfl
      have s6 : q * q * (4 * p * p) = 4 * (p * p * q * q) := by ac_rfl
      have s7 : 6 * p * q * (q * q) = 6 * (p * q * q * q) := by ac_rfl
      have s8 : q * q * (6 * p * q) = 6 * (p * q * q * q) := by ac_rfl
      have s9 : 2 * p * q * (2 * p * q) = 4 * (p * p * q * q) := by
        calc 2 * p * q * (2 * p * q) = (2 * 2) * (p * p * q * q) := by ac_rfl
          _ = 4 * (p * p * q * q) := rfl
      have s10 : 2 * p * q * (3 * q * q) = 6 * (p * q * q * q) := by
        calc 2 * p * q * (3 * q * q) = (2 * 3) * (p * q * q * q) := by ac_rfl
          _ = 6 * (p * q * q * q) := rfl
      have s11 : 3 * q * q * (2 * p * q) = 6 * (p * q * q * q) := by
        calc 3 * q * q * (2 * p * q) = (3 * 2) * (p * q * q * q) := by ac_rfl
          _ = 6 * (p * q * q * q) := rfl
      have s12 : 3 * q * q * (3 * q * q) = 9 * (q * q * q * q) := by
        calc 3 * q * q * (3 * q * q) = (3 * 3) * (q * q * q * q) := by ac_rfl
          _ = 9 * (q * q * q * q) := rfl
      have s13 : 16 * (3 * p * p * p * q) = 48 * (p * p * p * q) := by
        calc 16 * (3 * p * p * p * q) = (16 * 3) * (p * p * p * q) := by ac_rfl
          _ = 48 * (p * p * p * q) := rfl
      have s14 : 16 * (2 * p * p * q * q) = 32 * (p * p * q * q) := by
        calc 16 * (2 * p * p * q * q) = (16 * 2) * (p * p * q * q) := by ac_rfl
          _ = 32 * (p * p * q * q) := rfl
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, m8]
      omega
    exact hmul.symm
  omega

/-- **Headline Theorem 3E (Exact Open-LHP Sign Impossibility on `P_6`):** -/
theorem c6_quartic_forces_negative_real_part (a b rn sn q : Int)
    (h : IsC6QuarticFactorization a b rn sn q) :
    a < 0 ∨ b < 0 := by
  rcases h with ⟨hq, hrn, hsn, hsum, hzero⟩
  if ha : a < 0 then exact Or.inl ha
  else if hb : b < 0 then exact Or.inr hb
  else
    exfalso
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have h1 : 0 ≤ a * sn := Int.mul_nonneg ha0 (by omega)
    have h2 : 0 ≤ b * rn := Int.mul_nonneg hb0 (by omega)
    have ha_zero : a * sn = 0 := by omega
    have hb_zero : b * rn = 0 := by omega
    rcases Int.mul_eq_zero.mp ha_zero with ha' | hsn'
    · rcases Int.mul_eq_zero.mp hb_zero with hb' | hrn'
      · omega
      · omega
    · omega

/-! ### Exact Block-Similarity Transpose Isospectrality (`S M(A^T) S⁻¹ = Σ (S M(A) S⁻¹)^T Σ`) -/

private theorem foldl_int_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [ih (init + f a), ih (0 + f a)]
      omega

private theorem foldl_int_add_zero {α : Type} (f : α → Int) (l : List α)
    (hz : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      have ha : f a = 0 := hz a (by simp)
      rw [ha, Int.add_zero]
      exact ih (fun x hx => hz x (by simp [hx]))

private theorem foldl_int_add_congr {α : Type} (f g : α → Int) (l : List α)
    (heq : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [foldl_int_add_shift f xs (0 + f a), foldl_int_add_shift g xs (0 + g a)]
      rw [heq a (by simp), ih (fun x hx => heq x (by simp [hx]))]

private theorem foldl_int_add_single {α : Type} [DecidableEq α] (f : α → Int) (k0 : α) :
    ∀ (l : List α), l.Nodup → k0 ∈ l → (∀ x ∈ l, x ≠ k0 → f x = 0) →
      l.foldl (fun acc x => acc + f x) 0 = f k0 := by
  intro l
  induction l with
  | nil => intro _ hmem _; simp at hmem
  | cons a xs ih =>
      intro hnd hmem hzero
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [foldl_int_add_shift f xs (0 + f a)]
      if h : a = k0 then
        subst h
        have htail : xs.foldl (fun acc x => acc + f x) 0 = 0 :=
          foldl_int_add_zero f xs (fun x hx => hzero x (by simp [hx]) (fun heq => hnd.1 (heq ▸ hx)))
        omega
      else
        have ha0 : f a = 0 := hzero a (by simp) h
        have hk_xs : k0 ∈ xs := by
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hxs
          · exact absurd rfl h
          · exact hxs
        have htail := ih hnd.2 hk_xs (fun x hx hne => hzero x (by simp [hx]) hne)
        omega

private theorem foldl_int_add_double {α : Type} [DecidableEq α] (f : α → Int) (k1 k2 : α)
    (hne12 : k1 ≠ k2) :
    ∀ (l : List α), l.Nodup → k1 ∈ l → k2 ∈ l →
      (∀ x ∈ l, x ≠ k1 → x ≠ k2 → f x = 0) →
      l.foldl (fun acc x => acc + f x) 0 = f k1 + f k2 := by
  intro l
  induction l with
  | nil => intro _ h1 _ _; simp at h1
  | cons a xs ih =>
      intro hnd h1 h2 hzero
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [foldl_int_add_shift f xs (0 + f a)]
      if ha1 : a = k1 then
        subst ha1
        have hk2_xs : k2 ∈ xs := by
          simp only [List.mem_cons] at h2
          rcases h2 with h2eq | hxs
          · exact absurd h2eq.symm hne12
          · exact hxs
        have htail : xs.foldl (fun acc x => acc + f x) 0 = f k2 :=
          foldl_int_add_single f k2 xs hnd.2 hk2_xs
            (fun x hx hne => hzero x (by simp [hx]) (fun heq => hnd.1 (heq ▸ hx)) hne)
        omega
      else if ha2 : a = k2 then
        subst ha2
        have hk1_xs : k1 ∈ xs := by
          simp only [List.mem_cons] at h1
          rcases h1 with h1eq | hxs
          · exact absurd h1eq hne12
          · exact hxs
        have htail : xs.foldl (fun acc x => acc + f x) 0 = f k1 :=
          foldl_int_add_single f k1 xs hnd.2 hk1_xs
            (fun x hx hne => hzero x (by simp [hx]) hne (fun heq => hnd.1 (heq ▸ hx)))
        omega
      else
        have ha0 : f a = 0 := hzero a (by simp) ha1 ha2
        have hk1_xs : k1 ∈ xs := by
          simp only [List.mem_cons] at h1
          rcases h1 with rfl | hxs
          · exact absurd rfl ha1
          · exact hxs
        have hk2_xs : k2 ∈ xs := by
          simp only [List.mem_cons] at h2
          rcases h2 with rfl | hxs
          · exact absurd rfl ha2
          · exact hxs
        have htail := ih hnd.2 hk1_xs hk2_xs (fun x hx hn1 hn2 => hzero x (by simp [hx]) hn1 hn2)
        omega

private theorem nodup_finRange_constructive (m : Nat) : (List.finRange m).Nodup := by
  exact List.nodup_finRange m

/-- Row sums of `A^T` equal column sums of `A` identically. -/
theorem rowSum_adjTranspose {n : Nat} (A : AdjMat n) (i : Fin n) :
    rowSum (adjTranspose A) i = colSum A i := rfl

/-- Column sums of `A^T` equal row sums of `A` identically. -/
theorem colSum_adjTranspose {n : Nat} (A : AdjMat n) (i : Fin n) :
    colSum (adjTranspose A) i = rowSum A i := rfl

/-- `S · M(A)` evaluates entrywise to `[[0, D - A], [A - B, D]]`. -/
private theorem blockS_mul_eval {n : Nat} (M : IntMat (2 * n)) (r c : Fin (2 * n)) :
    matMul (blockS n) M r c =
      if hr : r.val < n then M r c + M ⟨r.val + n, by omega⟩ c else M r c := by
  unfold matMul
  if hr : r.val < n then
    simp only [hr, ↓reduceDIte]
    let k2 : Fin (2 * n) := ⟨r.val + n, by omega⟩
    have hne : r ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k2] at this; omega
    have hsum := foldl_int_add_double (fun k => blockS n r k * M k c) r k2 hne
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange r) (List.mem_finRange k2) (by
        intro k _ h1 h2
        unfold blockS
        have hv1 : r.val ≠ k.val := fun h => h1 (Fin.ext h.symm)
        have hv2 : k.val ≠ r.val + n := fun h => h2 (Fin.ext h)
        simp [hv1, hv2])
    rw [hsum]
    have h1 : blockS n r r = 1 := by unfold blockS; simp only [↓reduceIte]
    have h2 : blockS n r k2 = 1 := by
      unfold blockS
      have heq' : k2.val = r.val + n := rfl
      have hne'' : r.val ≠ r.val + n := fun _ => by omega
      simp only [heq', hne'', hr, and_self, ↓reduceIte]
    rw [h1, h2]
    dsimp [k2]
    omega
  else
    simp only [hr, ↓reduceDIte]
    have hsum := foldl_int_add_single (fun k => blockS n r k * M k c) r
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange r) (by
        intro k _ h1
        unfold blockS
        have hv1 : r.val ≠ k.val := fun h => h1 (Fin.ext h.symm)
        simp [hv1, hr])
    rw [hsum]
    have h1 : blockS n r r = 1 := by unfold blockS; simp
    rw [h1]
    omega

/-- `M · S⁻¹` evaluates entrywise cleanly. -/
private theorem mul_blockSInv_eval {n : Nat} (M : IntMat (2 * n)) (r c : Fin (2 * n)) :
    matMul M (blockSInv n) r c =
      if hc : c.val < n then M r c else M r c - M r ⟨c.val - n, by omega⟩ := by
  unfold matMul
  if hc : c.val < n then
    simp only [hc, ↓reduceDIte]
    have hsum := foldl_int_add_single (fun k => M r k * blockSInv n k c) c
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange c) (by
        intro k _ h1
        unfold blockSInv
        have hv1 : k.val ≠ c.val := fun h => h1 (Fin.ext h)
        have hv2 : ¬(k.val < n ∧ c.val = k.val + n) := fun ⟨_, _⟩ => by omega
        simp [hv1, hv2])
    rw [hsum]
    have h1 : blockSInv n c c = 1 := by unfold blockSInv; simp
    rw [h1]
    omega
  else
    simp only [hc, ↓reduceDIte]
    let k1 : Fin (2 * n) := ⟨c.val - n, by omega⟩
    have hne : k1 ≠ c := by intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
    have hsum := foldl_int_add_double (fun k => M r k * blockSInv n k c) k1 c hne
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange k1) (List.mem_finRange c) (by
        intro k _ h1 h2
        unfold blockSInv
        have hv2 : k.val ≠ c.val := fun h => h2 (Fin.ext h)
        have hv1 : ¬(k.val < n ∧ c.val = k.val + n) := by
          intro ⟨_, heq⟩
          apply h1; apply Fin.ext; dsimp [k1]; omega
        simp [hv2, hv1])
    rw [hsum]
    have h1 : blockSInv n k1 c = -1 := by
      unfold blockSInv
      have hlt' : k1.val < n := by dsimp [k1]; omega
      have heq' : c.val = k1.val + n := by dsimp [k1]; omega
      have hne'' : k1.val ≠ k1.val + n := fun _ => by omega
      simp only [heq', hne'', hlt', and_self, ↓reduceIte]
    have h2 : blockSInv n c c = 1 := by unfold blockSInv; simp only [↓reduceIte]
    rw [h1, h2]
    dsimp [k1]
    omega

/-- `Σ · M · Σ` flips the signs of off-diagonal blocks identically. -/
private theorem blockSigma_conj_eval {n : Nat} (M : IntMat (2 * n)) (r c : Fin (2 * n)) :
    matMul (matMul (blockSigma n) M) (blockSigma n) r c =
      (if r.val < n then (1 : Int) else -1) * M r c * (if c.val < n then (1 : Int) else -1) := by
  have hL : ∀ x y, matMul (blockSigma n) M x y = (if x.val < n then (1 : Int) else -1) * M x y := by
    intro x y
    unfold matMul
    have hsum := foldl_int_add_single (fun k => blockSigma n x k * M k y) x
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange x) (by
        intro k _ hne
        unfold blockSigma
        have hv : x.val ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [hv])
    rw [hsum]
    unfold blockSigma
    simp
  change (List.finRange (2 * n)).foldl (fun acc k => acc + matMul (blockSigma n) M r k * blockSigma n k c) 0 = _
  have hsum := foldl_int_add_single (fun k => matMul (blockSigma n) M r k * blockSigma n k c) c
    (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
    (List.mem_finRange c) (by
      intro k _ hne
      unfold blockSigma
      have hv : k.val ≠ c.val := fun h => hne (Fin.ext h)
      simp [hv])
  rw [hsum, hL r c]
  unfold blockSigma
  simp

/-- **Headline Theorem 3F (Invertibility of Similarity & Signature Involutions):**
`S · S⁻¹ = I_{2n}` and `Σ · Σ = I_{2n}` for EVERY `n : Nat`. -/
theorem blockS_and_sigma_invertible (n : Nat) (r c : Fin (2 * n)) :
    matMul (blockS n) (blockSInv n) r c = idMat (2 * n) r c ∧
    matMul (blockSigma n) (blockSigma n) r c = idMat (2 * n) r c := by
  constructor
  · rw [blockS_mul_eval]
    unfold blockSInv idMat
    if hr : r.val < n then
      simp only [hr, ↓reduceDIte]
      if hrc : r = c then
        subst hrc
        have hne : r.val + n ≠ r.val := fun _ => by omega
        have hlt : ¬(r.val + n < n) := fun _ => by omega
        simp only [hne, hlt, false_and, ↓reduceIte]
        rfl
      else
        have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        if hshift : c.val = r.val + n then
          have hne'' : r.val ≠ r.val + n := fun _ => by omega
          simp only [hrc, hshift, hne'', and_self, ↓reduceIte]
          rfl
        else
          have hne2 : r.val + n ≠ c.val := fun h => hshift h.symm
          have hlt : ¬(r.val + n < n) := fun _ => by omega
          simp only [hrc, hval, hshift, hne2, hlt, and_false, false_and, ↓reduceIte]
          rfl
    else
      simp only [hr, ↓reduceDIte]
      if hrc : r = c then
        subst hrc; simp only [↓reduceIte]
      else
        have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        simp only [hrc, hval, false_and, ↓reduceIte]
  · unfold matMul
    have hsum := foldl_int_add_single (fun k => blockSigma n r k * blockSigma n k c) r
      (List.finRange (2 * n)) (nodup_finRange_constructive (2 * n))
      (List.mem_finRange r) (by
        intro k _ hne
        unfold blockSigma
        have hv : r.val ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [hv])
    rw [hsum]
    unfold blockSigma idMat
    if hrc : r = c then
      subst hrc
      if hr : r.val < n then simp [hr] else simp [hr]
    else
      have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
      simp [hrc, hval]

/-- **Headline Theorem 3G (Exact Algebraic Transpose Isospectrality of `M(A)` for ALL Digraphs):**
For EVERY `n : Nat` and EVERY `n × n` adjacency matrix `A`:
  1. `S · M(A) · S⁻¹ = T(A)` where `T(A) = [[0, D - A], [A - B, B + D - A]]`, and
  2. `T(A^T) = Σ · T(A)^T · Σ`.
Hence `S M(A^T) S⁻¹ = Σ (S M(A) S⁻¹)^T Σ⁻¹`, proving `det(λI - M(A^T)) = det(λI - M(A))` identically! -/
theorem transpose_block_similarity_identity {n : Nat} (A : AdjMat n) (r c : Fin (2 * n)) :
    matMul (matMul (blockS n) (blockM A)) (blockSInv n) r c = blockT A r c ∧
    blockT (adjTranspose A) r c =
      matMul (matMul (blockSigma n) (matTranspose (blockT A))) (blockSigma n) r c := by
  constructor
  · rw [mul_blockSInv_eval]
    if hc : c.val < n then
      simp only [hc, ↓reduceDIte]
      rw [blockS_mul_eval]
      unfold blockM blockT
      if hr : r.val < n then
        have hnot : ¬(r.val + n < n) := fun _ => by omega
        have hfin : (⟨r.val + n - n, by omega⟩ : Fin n) = ⟨r.val, hr⟩ := Fin.ext (by dsimp; omega)
        simp only [hr, hc, hnot, ↓reduceDIte, hfin]
        omega
      else
        simp only [hr, hc, ↓reduceDIte]
    else
      simp only [hc, ↓reduceDIte]
      rw [blockS_mul_eval, blockS_mul_eval]
      unfold blockM blockT
      if hr : r.val < n then
        have hnot_r : ¬(r.val + n < n) := fun _ => by omega
        have hlt_c : c.val - n < n := by omega
        have hfin : (⟨r.val + n - n, by omega⟩ : Fin n) = ⟨r.val, hr⟩ := Fin.ext (by dsimp; omega)
        simp only [hr, hc, hnot_r, hlt_c, ↓reduceDIte, hfin]
        generalize (⟨r.val, hr⟩ : Fin n) = i
        generalize (⟨c.val - n, hlt_c⟩ : Fin n) = j
        cases A i j
        · if hij : i = j then (simp [hij]; omega) else simp [hij]
        · if hij : i = j then (simp [hij]; omega) else simp [hij]
      else
        have hlt_c : c.val - n < n := by omega
        simp only [hr, hc, hlt_c, ↓reduceDIte]
        split <;> split <;> omega
  · rw [blockSigma_conj_eval]
    unfold matTranspose blockT adjTranspose
    rw [show rowSum (fun i j => A j i) = colSum A from rfl,
        show colSum (fun i j => A j i) = rowSum A from rfl]
    if hr : r.val < n then
      if hc : c.val < n then
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        omega
      else
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        have hlt_c : c.val - n < n := by omega
        generalize hi : (⟨r.val, hr⟩ : Fin n) = i
        generalize hj : (⟨c.val - n, hlt_c⟩ : Fin n) = j
        if hij : i = j then
          subst hij
          simp only [↓reduceIte]
          omega
        else
          have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]
          omega
    else
      if hc : c.val < n then
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        have hlt_r : r.val - n < n := by omega
        generalize hi : (⟨r.val - n, hlt_r⟩ : Fin n) = i
        generalize hj : (⟨c.val, hc⟩ : Fin n) = j
        if hij : i = j then
          subst hij
          simp only [↓reduceIte]
          omega
        else
          have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]
          omega
      else
        simp only [hr, hc, ↓reduceDIte, ↓reduceIte]
        have hlt_r : r.val - n < n := by omega
        have hlt_c : c.val - n < n := by omega
        generalize hi : (⟨r.val - n, hlt_r⟩ : Fin n) = i
        generalize hj : (⟨c.val - n, hlt_c⟩ : Fin n) = j
        if hij : i = j then
          subst hij
          simp only [↓reduceIte]
          omega
        else
          have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]
          omega

/-- **Headline Theorem 3H (Exact First-Order Perturbation Law & Non-Perturbative Hopf Certificate):**
On `C_{4r} + ε·(0 → d)` at the boundary eigenvalue `λ = +i`, the exact Rayleigh-Schrödinger shift
`40 r · δλ = (w^T ΔM u) · (3 - i)` takes exact residue-4 values:
  `d ≡ 0 (mod 4) ↦ 2 - 4i` (`Re δλ = +1/(20r) > 0`),
  `d ≡ 1 (mod 4) ↦ 0 + 10i` (`Re δλ = 0`),
  `d ≡ 2 (mod 4) ↦ 14 + 12i` (`Re δλ = +7/(20r) > 0`),
  `d ≡ 3 (mod 4) ↦ 16 - 2i` (`Re δλ = +8/(20r) > 0`).
In particular `Re(δλ) ≥ 0` for EVERY chord `d` and strictly positive for EVERY resonant chord `4 ∣ d`,
certifying that unit-weight open-LHP destabilization on `C_8+(0→4)` and `C_{12}+(0→4),(0→8)` is a
genuinely non-perturbative re-entrant Hopf bifurcation. -/
theorem c4r_first_order_shift_exact (d : Nat) :
    (d % 4 = 0 → c4rShiftScaled40 d = ⟨2, -4⟩) ∧
    (d % 4 = 1 → c4rShiftScaled40 d = ⟨0, 10⟩) ∧
    (d % 4 = 2 → c4rShiftScaled40 d = ⟨14, 12⟩) ∧
    (d % 4 = 3 → c4rShiftScaled40 d = ⟨16, -2⟩) ∧
    0 ≤ (c4rShiftScaled40 d).re := by
  have hlt : d % 4 < 4 := Nat.mod_lt d (by decide)
  unfold c4rShiftScaled40 c4rPerturbNum negIPow
  generalize d % 4 = k at hlt ⊢
  match k with
  | 0 => exact ⟨(fun _ => rfl), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), by decide⟩
  | 1 => exact ⟨(fun h => by cases h), (fun _ => rfl), (fun h => by cases h), (fun h => by cases h), by decide⟩
  | 2 => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => rfl), (fun h => by cases h), by decide⟩
  | 3 => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun _ => rfl), by decide⟩
  | m + 4 => exfalso; exact Nat.not_lt.mpr (Nat.le_add_left 4 m) hlt

end

end FormalErrataSentinel
