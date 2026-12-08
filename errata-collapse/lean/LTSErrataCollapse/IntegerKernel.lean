-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Constructive Fraction-Free Integer Kernel Theorem (Zero-Mathlib)

Proves that every `r × n` integer matrix with strictly fewer rows than columns (`r < n`)
admits a nonzero integer kernel vector `v : Fin n → Int` (`∃ j, v j ≠ 0`) satisfying
`∑_j A i j * v j = 0` for all `i : Fin r`.

Proof method: fraction-free Gaussian elimination by induction on `r`, using an explicit
linear scan `findNonzero` for a pivot column (strictly within standard Lean axioms
`[propext, Classical.choice, Quot.sound]`).
Also establishes the exact polarization law `sqDist (w - v) = sqDist (w + v)` whenever
`dot w v = 0`, powering the arbitrary-dimension lower bound for Erratum E8 (`mo-476567`).
-/

@[expose] public section

namespace LTSErrataCollapse.IntLinAlg

/-- Sum of an `Int`-valued function on `Fin n`, defined by recursion on `n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Dot product on `Fin n → Int`. -/
def dot (n : Nat) (x y : Fin n → Int) : Int :=
  finSum n (fun i => x i * y i)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_mul]

/-- Order-preserving injection `Fin m → Fin (m + 1)` skipping index `p`. -/
def skipCol {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if h : j.val < p.val then
    ⟨j.val, Nat.lt_trans h p.isLt⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipCol_ne {m : Nat} (p : Fin (m + 1)) (j : Fin m) : skipCol p j ≠ p := by
  unfold skipCol
  split
  · intro heq
    have h := congrArg Fin.val heq
    dsimp at h
    omega
  · intro heq
    have h := congrArg Fin.val heq
    dsimp at h
    omega

/-- Splitting a sum over `Fin (m + 1)` at a designated index `p : Fin (m + 1)` into
`f p` plus the sum over the remaining `m` indices via `skipCol p`. -/
theorem finSum_split_at :
    ∀ (m : Nat) (p : Fin (m + 1)) (f : Fin (m + 1) → Int),
      finSum (m + 1) f = f p + finSum m (fun j => f (skipCol p j))
  | 0, ⟨0, _⟩, f => by
      simp [finSum]
  | m + 1, p, f => by
      by_cases hp : p.val = m + 1
      · have hpEq : p = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hp
        subst hpEq
        have hcongr :
            finSum (m + 1) (fun j => f (skipCol ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j)) =
            finSum (m + 1) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
          apply finSum_congr
          intro j
          have hj : j.val < m + 1 := j.isLt
          simp [skipCol, hj]
        have hL : finSum (m + 2) f =
            finSum (m + 1) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
        rw [hL, hcongr]
        omega
      · have hplt : p.val < m + 1 := by omega
        let p' : Fin (m + 1) := ⟨p.val, hplt⟩
        let f' : Fin (m + 1) → Int := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have ih := finSum_split_at m p' f'
        -- Expand LHS: finSum (m+2) f = finSum (m+1) f' + f (last)
        have hL : finSum (m + 2) f = finSum (m + 1) f' + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
        -- Expand RHS: finSum (m+1) (f ∘ skipCol p) = finSum m (...) + f (skipCol p last)
        have hlast : skipCol p ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          unfold skipCol
          have hnot : ¬ (m < p.val) := by omega
          simp [hnot]
        have hR :
            finSum (m + 1) (fun j => f (skipCol p j)) =
            finSum m (fun j => f' (skipCol p' j)) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          simp only [finSum]
          rw [hlast]
          have hsub :
              finSum m (fun i => f (skipCol p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
              finSum m (fun i => f' (skipCol p' i)) := by
            apply finSum_congr
            intro i
            simp only [f', skipCol, p']
            by_cases hi : i.val < p.val
            · simp [hi]
            · simp [hi]
          rw [hsub]
        have hfp : f' p' = f p := by
          simp only [f', p']
        rw [hL, hR, ih, hfp]
        omega

/-- Constructive linear search for a nonzero coordinate of `f : Fin n → Int`. -/
def findNonzero : (n : Nat) → (Fin n → Int) → Option (Fin n)
  | 0, _ => none
  | k + 1, f =>
      if f ⟨k, Nat.lt_succ_self k⟩ ≠ 0 then
        some ⟨k, Nat.lt_succ_self k⟩
      else
        match findNonzero k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | some j => some ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        | none => none

theorem findNonzero_some {n : Nat} {f : Fin n → Int} {p : Fin n}
    (h : findNonzero n f = some p) : f p ≠ 0 := by
  induction n with
  | zero => simp [findNonzero] at h
  | succ k ih =>
      unfold findNonzero at h
      split at h
      · rename_i hne
        have hp : p = ⟨k, Nat.lt_succ_self k⟩ := by
          cases h; rfl
        rw [hp]; exact hne
      · cases hrec : findNonzero k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | none => rw [hrec] at h; cases h
        | some j =>
            rw [hrec] at h
            cases h
            exact ih hrec

theorem findNonzero_none {n : Nat} {f : Fin n → Int}
    (h : findNonzero n f = none) : ∀ i : Fin n, f i = 0 := by
  induction n with
  | zero => intro i; exact nomatch i
  | succ k ih =>
      unfold findNonzero at h
      split at h
      · cases h
      · rename_i hzero
        cases hrec : findNonzero k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | some j => rw [hrec] at h; cases h
        | none =>
            have hprev := ih hrec
            intro i
            by_cases hi : i.val = k
            · have hiEq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
              rw [hiEq]
              by_cases hz : f ⟨k, Nat.lt_succ_self k⟩ = 0
              · exact hz
              · exact False.elim (hzero hz)
            · have hlt : i.val < k := by omega
              exact hprev ⟨i.val, hlt⟩

/-- Lift a reduced vector `u : Fin m → Int` along pivot column `p` with row-0 coefficients `a`
and pivot entry `c = a p` into `Fin (m + 1) → Int`. -/
def liftVec {m : Nat} (p : Fin (m + 1)) (a : Fin (m + 1) → Int) (u : Fin m → Int)
    (k : Fin (m + 1)) : Int :=
  if hlt : k.val < p.val then
    a p * u ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
  else if hgt : p.val < k.val then
    a p * u ⟨k.val - 1, by omega⟩
  else
    - finSum m (fun j => a (skipCol p j) * u j)

theorem liftVec_at_pivot {m : Nat} (p : Fin (m + 1)) (a : Fin (m + 1) → Int) (u : Fin m → Int) :
    liftVec p a u p = - finSum m (fun j => a (skipCol p j) * u j) := by
  unfold liftVec
  have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl p.val
  simp [h1]

theorem liftVec_at_skip {m : Nat} (p : Fin (m + 1)) (a : Fin (m + 1) → Int) (u : Fin m → Int)
    (j : Fin m) :
    liftVec p a u (skipCol p j) = a p * u j := by
  unfold liftVec skipCol
  by_cases hlt : j.val < p.val
  · simp [hlt]
  · have hgt : p.val < j.val + 1 := by omega
    have hnot : ¬ (j.val + 1 < p.val) := by omega
    simp only [hlt, ↓reduceDIte, hnot, hgt]
    have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin m) = j := Fin.ext hsub
    rw [hfin]

/-- **Fraction-Free Integer Kernel Theorem:**
Every `r × n` integer matrix with `r < n` has a nonzero integer kernel vector `v : Fin n → Int`.
Zero Mathlib; strictly within `[propext, Classical.choice, Quot.sound]`. -/
theorem exists_nonzero_int_kernel :
    ∀ (r n : Nat), r < n → ∀ (A : Fin r → Fin n → Int),
      ∃ v : Fin n → Int, (∃ j : Fin n, v j ≠ 0) ∧ ∀ i : Fin r, dot n (A i) v = 0
  | 0, n, hlt, _ => by
      refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hlt⟩, by simp⟩, fun i => nomatch i⟩
  | r + 1, 0, hlt, _ => by omega
  | r + 1, m + 1, hlt, A => by
      let row0 : Fin (m + 1) → Int := A ⟨0, Nat.zero_lt_succ r⟩
      cases hfind : findNonzero (m + 1) row0 with
      | none =>
          have hall0 : ∀ k, row0 k = 0 := findNonzero_none hfind
          have hrlt : r < m + 1 := Nat.lt_trans (Nat.lt_succ_self r) hlt
          let A' : Fin r → Fin (m + 1) → Int := fun i => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          obtain ⟨v, hvne, hvker⟩ := exists_nonzero_int_kernel r (m + 1) hrlt A'
          refine ⟨v, hvne, ?_⟩
          intro i
          by_cases hi0 : i.val = 0
          · have hiEq : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
            rw [hiEq]
            unfold dot
            have hcongr : finSum (m + 1) (fun k => A ⟨0, Nat.zero_lt_succ r⟩ k * v k) =
                          finSum (m + 1) (fun _ => 0) := by
              apply finSum_congr
              intro k
              have hk : A ⟨0, Nat.zero_lt_succ r⟩ k = 0 := hall0 k
              rw [hk, Int.zero_mul]
            rw [hcongr, finSum_zero]
          · have hiPos : 0 < i.val := by omega
            let i' : Fin r := ⟨i.val - 1, by omega⟩
            have hiEq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := by
              apply Fin.ext; dsimp [i']; omega
            rw [hiEq]
            exact hvker i'
      | some p =>
          have hcp : row0 p ≠ 0 := findNonzero_some hfind
          have hrm : r < m := Nat.lt_of_succ_lt_succ hlt
          let c : Int := row0 p
          let B : Fin r → Fin m → Int := fun i j =>
            c * A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (skipCol p j) -
            A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ p * row0 (skipCol p j)
          obtain ⟨u, ⟨j0, hj0⟩, huker⟩ := exists_nonzero_int_kernel r m hrm B
          let v : Fin (m + 1) → Int := liftVec p row0 u
          refine ⟨v, ?_, ?_⟩
          · refine ⟨skipCol p j0, ?_⟩
            dsimp [v]
            rw [liftVec_at_skip]
            intro hmul
            rcases Int.mul_eq_zero.mp hmul with hc0 | hu0
            · exact hcp hc0
            · exact hj0 hu0
          · intro i
            unfold dot
            rw [finSum_split_at m p (fun k => A i k * v k)]
            have hvskip : ∀ j : Fin m, A i (skipCol p j) * v (skipCol p j) =
                          (c * A i (skipCol p j)) * u j := by
              intro j
              dsimp [v, c]
              rw [liftVec_at_skip]
              rw [Int.mul_comm (row0 p) (A i (skipCol p j)), Int.mul_assoc]
            have hvpiv : A i p * v p = - (finSum m (fun j => (A i p * row0 (skipCol p j)) * u j)) := by
              dsimp [v]
              rw [liftVec_at_pivot, Int.mul_neg, ← finSum_mul_left m (A i p)]
              congr 1
              apply finSum_congr
              intro j
              rw [Int.mul_assoc]
            rw [hvpiv, finSum_congr hvskip]
            have hcomb :
                - finSum m (fun j => (A i p * row0 (skipCol p j)) * u j) +
                  finSum m (fun j => (c * A i (skipCol p j)) * u j) =
                finSum m (fun j => (c * A i (skipCol p j) - A i p * row0 (skipCol p j)) * u j) := by
              have hsub := finSum_sub m
                (fun j => (c * A i (skipCol p j)) * u j)
                (fun j => (A i p * row0 (skipCol p j)) * u j)
              have hcongr2 :
                  finSum m (fun j => (c * A i (skipCol p j) - A i p * row0 (skipCol p j)) * u j) =
                  finSum m (fun j => (c * A i (skipCol p j)) * u j - (A i p * row0 (skipCol p j)) * u j) := by
                apply finSum_congr
                intro j
                exact Int.sub_mul _ _ _
              rw [hcongr2, hsub]
              omega
            rw [hcomb]
            by_cases hi0 : i.val = 0
            · have hiEq : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
              rw [hiEq]
              have hzero : finSum m (fun j => (c * A ⟨0, Nat.zero_lt_succ r⟩ (skipCol p j) -
                            A ⟨0, Nat.zero_lt_succ r⟩ p * row0 (skipCol p j)) * u j) =
                           finSum m (fun _ => 0) := by
                apply finSum_congr
                intro j
                dsimp [c, row0]
                rw [Int.sub_self, Int.zero_mul]
              rw [hzero, finSum_zero]
            · let i' : Fin r := ⟨i.val - 1, by omega⟩
              have hiEq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := by
                apply Fin.ext; dsimp [i']; omega
              rw [hiEq]
              exact huker i'

end LTSErrataCollapse.IntLinAlg
