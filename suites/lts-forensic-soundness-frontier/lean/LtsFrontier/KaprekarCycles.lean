-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  LtsFrontier/KaprekarCycles.lean

  Complete machine-checked constructions, minimal-period proofs, orbit
  disjointness, exact family enumerations, formal power series generating
  function identities, and linear recurrences for decimal Kaprekar cycles:

  1. Universal Affine Renormalization Equivariance (`kapStep_shift_eNZ_e36`
     and `kapStep_shift_e36`): exact decidable prefix-certificate lifting of
     base transitions to all `(k, t) : Nat × Nat` via `h + k • eNZ + t • e36`.
  2. OEIS A164736 (Chai Wah Wu, Apr 13, 2024 — 5-cycles; 0 proofs/reductions
     on `open-math-agents`):
     - All 6 disjoint two-parameter 5-cycle families (`11+9k+2t`, `13+9k+2t` ×2,
       `15+9k+2t` ×2, `17+9k+2t`), proved minimal period 5 for ALL `k, t : Nat`.
     - Complete 30-state fingerprint orbit disjointness across all 6 families and
       all `(k, t) ∈ ℕ²`.
     - Exact family count `F5 n`, exact degree-11 generating function identity
       `(1 - x^9)(1 - x^2) F5(x) = x^11 + 2x^13 + 2x^15 + x^17`, exact reduced
       degree-9 identity `(1 - x)(1 - x^2)(1 + x^3 + x^6) F5(x) = x^11 - x^12 + 2x^13 - x^14 + x^15`,
       and Chai Wah Wu's exact order-9 linear recurrence for ALL `n ≥ 16`.
  3. OEIS A164735 (Kauers & Koutschan, JIS 26 (2023) Conjecture 23 & Chai Wah
     Wu, Apr 13, 2024 — 3-cycles; direct victim of `wiki.lefttosolve.com`
     1,000-char prefix truncation equating `balanced` and `¬balanced`):
     - Complete unbalanced 3-parameter family `unbal3_s0 a b c` (width `8 + 2(a+b+c)`):
       proved minimal period 3, injective, orbit-disjoint, and strictly
       non-balanced (`¬isBalanced`) for ALL `a, b, c : Nat`.
     - Complete balanced 6-parameter canonical family `bal3Canon r0 m p r3 q k`
       (width `10 + 9k + 6m + 2(r0+r3+p+q)`): proved minimal period 3, injective,
       orbit-disjoint, and covering EVERY balanced 3-cycle with `1 ≤ d0,d1,d2,d4`
       and `¬(d1 = d2 ∧ d2 = d4)`.
     - Complete combined family count `F3 n = F3_bal n + F3_unbal n`, Kauers &
       Koutschan's exact degree-23 formal power series identity for ALL `n : Nat`,
       and Chai Wah Wu's exact order-23 recurrence for ALL `n ≥ 26`.
  4. Infinite 7-Cycle Family (`6 + 2t`) & Both 5-Digit 4-Cycles (`61974`, `62964`):
     - Proved exact minimal period 7 for ALL `t : Nat` with complete orbit
       disjointness, plus exact minimal period 4 for `61974` and `62964`.

  Zero Mathlib, zero `sorry`, zero `Classical.choice`.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier.KaprekarCore

namespace LtsFrontier.KaprekarCycles

open LtsFrontier.KaprekarCore

section

/-! ## Section 1: Interior Balance Predicate & Universal Affine Renormalization -/

/-- Interior-balanced histogram predicate: `h_d = h_{9-d}` for `d ∈ {1, 2, 3, 4}`. -/
def isBalanced (h : Hist) : Prop :=
  h.h1 = h.h8 ∧ h.h2 = h.h7 ∧ h.h3 = h.h6 ∧ h.h4 = h.h5

theorem balancedHist_isBalanced (d0 d1 d2 d3 d4 k : Nat) :
    isBalanced (balancedHist d0 d1 d2 d3 d4 k) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Add `k • eNZ + t • e36` to a histogram `h`. -/
def shiftHist (h : Hist) (k t : Nat) : Hist :=
  ⟨h.h0, h.h1 + k, h.h2 + k, h.h3 + k + t, h.h4 + k,
   h.h5 + k, h.h6 + k + t, h.h7 + k, h.h8 + k, h.h9 + k⟩

/-- Add `t • e36` to a histogram `h` (`shiftHist h 0 t`). -/
def shiftE36 (h : Hist) (t : Nat) : Hist :=
  ⟨h.h0, h.h1, h.h2, h.h3 + t, h.h4,
   h.h5, h.h6 + t, h.h7, h.h8, h.h9⟩

theorem shiftHist_width (h : Hist) (k t : Nat) :
    (shiftHist h k t).width = h.width + 9 * k + 2 * t := by
  dsimp only [shiftHist, Hist.width]; omega

theorem shiftE36_width (h : Hist) (t : Nat) :
    (shiftE36 h t).width = h.width + 2 * t := by
  dsimp only [shiftE36, Hist.width]; omega

theorem shiftHist_inj {a b : Hist} {k t : Nat}
    (heq : shiftHist a k t = shiftHist b k t) : a = b := by
  cases a; cases b
  simp only [shiftHist, Hist.mk.injEq] at heq
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := heq
  simp only [Hist.mk.injEq]
  refine ⟨e0, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩

theorem shiftE36_inj {a b : Hist} {t : Nat}
    (heq : shiftE36 a t = shiftE36 b t) : a = b := by
  cases a; cases b
  simp only [shiftE36, Hist.mk.injEq] at heq
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := heq
  simp only [Hist.mk.injEq]
  refine ⟨e0, e1, e2, by omega, e4, e5, by omega, e7, e8, e9⟩

/-- Prefix-sum accessors indexed by `1..9`. -/
def getU (h : Hist) : Nat → Nat
  | 1 => U1 h | 2 => U2 h | 3 => U3 h | 4 => U4 h | 5 => U5 h
  | 6 => U6 h | 7 => U7 h | 8 => U8 h | _ => U9 h

def getL (h : Hist) : Nat → Nat
  | 1 => L1 h | 2 => L2 h | 3 => L3 h | 4 => L4 h | 5 => L5 h
  | 6 => L6 h | 7 => L7 h | 8 => L8 h | _ => L9 h

/-- Pattern-matched `t`-slope of prefix sums `U_j, L_j` under `+ t • e36` (reduces by `rfl`). -/
def tSlope : Nat → Nat
  | 4 | 5 | 6 => 1
  | 7 | 8 | 9 => 2
  | _ => 0

/-- Branch upper-bound checker for `+ k • eNZ + t • e36`. -/
def chkUB5 (h : Hist) (d y target tk tt : Nat) : Bool :=
  let uj := 10 - d - y
  let lj := y + 1
  (decide (getU h uj ≤ target) && decide (uj ≤ tk) && decide (tSlope uj ≤ tt)) ||
  (decide (getL h lj ≤ target) && decide (y ≤ tk) && decide (tSlope lj ≤ tt))

/-- Branch lower-bound witness checker for `+ k • eNZ + t • e36`. -/
def chkWit5 (h : Hist) (d y target tk tt : Nat) : Bool :=
  let uj := 10 - d - y
  let lj := y + 1
  decide (target ≤ h.width / 2) && decide (target ≤ getU h uj) && decide (target ≤ getL h lj) &&
  decide (tk ≤ 4) && decide (tt ≤ 1) &&
  decide (tk ≤ uj) && decide (tt ≤ tSlope uj) &&
  decide (tk ≤ y) && decide (tt ≤ tSlope lj)

/-- Branch upper-bound checker for `+ t • e36` (`k = 0`). -/
def chkUB7 (h : Hist) (d y target tt : Nat) : Bool :=
  let uj := 10 - d - y
  let lj := y + 1
  (decide (h.width / 2 ≤ target) && decide (1 ≤ tt)) ||
  (decide (getU h uj ≤ target) && decide (tSlope uj ≤ tt)) ||
  (decide (getL h lj ≤ target) && decide (tSlope lj ≤ tt))

/-- Branch lower-bound witness checker for `+ t • e36`. -/
def chkWit7 (h : Hist) (d y target tt : Nat) : Bool :=
  let uj := 10 - d - y
  let lj := y + 1
  decide (target ≤ h.width / 2) && decide (target ≤ getU h uj) && decide (target ≤ getL h lj) &&
  decide (tt ≤ 1) && decide (tt ≤ tSlope uj) && decide (tt ≤ tSlope lj)

def allBranchesUB5 (h : Hist) (d target tk tt : Nat) : Nat → Bool
  | 0 => chkUB5 h d 0 target tk tt
  | n + 1 => chkUB5 h d (n + 1) target tk tt && allBranchesUB5 h d target tk tt n

def anyBranchWit5 (h : Hist) (d target tk tt : Nat) : Nat → Bool
  | 0 => chkWit5 h d 0 target tk tt
  | n + 1 => chkWit5 h d (n + 1) target tk tt || anyBranchWit5 h d target tk tt n

def allBranchesUB7 (h : Hist) (d target tt : Nat) : Nat → Bool
  | 0 => chkUB7 h d 0 target tt
  | n + 1 => chkUB7 h d (n + 1) target tt && allBranchesUB7 h d target tt n

def anyBranchWit7 (h : Hist) (d target tt : Nat) : Nat → Bool
  | 0 => chkWit7 h d 0 target tt
  | n + 1 => chkWit7 h d (n + 1) target tt || anyBranchWit7 h d target tt n

/-- Base-state non-negativity of all 10 `buildOutput` integer entries. -/
def baseOutNonneg (h : Hist) : Bool :=
  let m := h.width / 2
  let p := h.width % 2
  let q1 := C1 h; let q2 := C2 h; let q3 := C3 h; let q4 := C4 h
  let q5 := C5 h; let q6 := C6 h; let q7 := C7 h; let q8 := C8 h; let q9 := C9 h
  let c0 := m - q1
  let c1 := q1 - q2; let c2 := q2 - q3; let c3 := q3 - q4; let c4 := q4 - q5
  let c5 := q5 - q6; let c6 := q6 - q7; let c7 := q7 - q8; let c8 := q8 - q9
  let c9 := q9
  let r := minNonzero c1 c2 c3 c4 c5 c6 c7 c8 c9
  let s := maxNonzero c1 c2 c3 c4 c5 c6 c7 c8 c9
  decide ((0 : Int) ≤ (c9 : Int) + adjRS r s 0) &&
  decide ((0 : Int) ≤ (c1 + c8 : Int) + adjRS r s 1) &&
  decide ((0 : Int) ≤ (c2 + c7 : Int) + adjRS r s 2) &&
  decide ((0 : Int) ≤ (c3 + c6 : Int) + adjRS r s 3) &&
  decide ((0 : Int) ≤ (c4 + c5 : Int) + adjRS r s 4) &&
  decide ((0 : Int) ≤ (c4 + c5 : Int) + adjRS r s 5) &&
  decide ((0 : Int) ≤ (c3 + c6 : Int) + adjRS r s 6) &&
  decide ((0 : Int) ≤ (c2 + c7 : Int) + adjRS r s 7) &&
  decide ((0 : Int) ≤ (c1 + c8 : Int) + adjRS r s 8) &&
  decide ((0 : Int) ≤ (c9 + 2 * c0 + p : Int) + adjRS r s 9)

/-- Complete decidable renormalization certificate for `h ↦ h + k • eNZ + t • e36`. -/
def renormCert5 (h : Hist) : Bool :=
  let q1 := C1 h; let q2 := C2 h; let q3 := C3 h; let q4 := C4 h
  let q5 := C5 h; let q6 := C6 h; let q7 := C7 h; let q8 := C8 h; let q9 := C9 h
  let c1 := q1 - q2; let c2 := q2 - q3; let c8 := q8 - q9; let c9 := q9
  allBranchesUB5 h 9 q9 0 0 0 && anyBranchWit5 h 9 q9 0 0 0 &&
  allBranchesUB5 h 8 q8 1 0 1 && anyBranchWit5 h 8 q8 1 0 1 &&
  allBranchesUB5 h 7 q7 1 0 2 && anyBranchWit5 h 7 q7 1 0 2 &&
  allBranchesUB5 h 6 q6 2 0 3 && anyBranchWit5 h 6 q6 2 0 3 &&
  allBranchesUB5 h 5 q5 2 0 4 && anyBranchWit5 h 5 q5 2 0 4 &&
  allBranchesUB5 h 4 q4 3 0 5 && anyBranchWit5 h 4 q4 3 0 5 &&
  allBranchesUB5 h 3 q3 3 1 6 && anyBranchWit5 h 3 q3 3 1 6 &&
  allBranchesUB5 h 2 q2 4 1 7 && anyBranchWit5 h 2 q2 4 1 7 &&
  allBranchesUB5 h 1 q1 4 1 8 && anyBranchWit5 h 1 q1 4 1 8 &&
  decide (q9 ≤ q8 ∧ q8 ≤ q7 ∧ q7 ≤ q6 ∧ q6 ≤ q5 ∧ q5 ≤ q4 ∧ q4 ≤ q3 ∧ q3 ≤ q2 ∧ q2 ≤ q1 ∧ q1 ≤ h.width / 2) &&
  decide (0 < c1 ∨ 0 < c2) && decide (0 < c9 ∨ 0 < c8) &&
  baseOutNonneg h

/-- Complete decidable renormalization certificate for `h ↦ h + t • e36`. -/
def renormCert7 (h : Hist) : Bool :=
  let q1 := C1 h; let q2 := C2 h; let q3 := C3 h; let q4 := C4 h
  let q5 := C5 h; let q6 := C6 h; let q7 := C7 h; let q8 := C8 h; let q9 := C9 h
  let c1 := q1 - q2; let c2 := q2 - q3; let c3 := q3 - q4; let c4 := q4 - q5
  let c5 := q5 - q6; let c6 := q6 - q7; let c7 := q7 - q8; let c8 := q8 - q9; let c9 := q9
  allBranchesUB7 h 9 q9 0 0 && anyBranchWit7 h 9 q9 0 0 &&
  allBranchesUB7 h 8 q8 0 1 && anyBranchWit7 h 8 q8 0 1 &&
  allBranchesUB7 h 7 q7 0 2 && anyBranchWit7 h 7 q7 0 2 &&
  allBranchesUB7 h 6 q6 0 3 && anyBranchWit7 h 6 q6 0 3 &&
  allBranchesUB7 h 5 q5 0 4 && anyBranchWit7 h 5 q5 0 4 &&
  allBranchesUB7 h 4 q4 0 5 && anyBranchWit7 h 4 q4 0 5 &&
  allBranchesUB7 h 3 q3 1 6 && anyBranchWit7 h 3 q3 1 6 &&
  allBranchesUB7 h 2 q2 1 7 && anyBranchWit7 h 2 q2 1 7 &&
  allBranchesUB7 h 1 q1 1 8 && anyBranchWit7 h 1 q1 1 8 &&
  decide (q9 ≤ q8 ∧ q8 ≤ q7 ∧ q7 ≤ q6 ∧ q6 ≤ q5 ∧ q5 ≤ q4 ∧ q4 ≤ q3 ∧ q3 ≤ q2 ∧ q2 ≤ q1 ∧ q1 ≤ h.width / 2) &&
  decide (0 < c1 ∨ 0 < c2 ∨ 0 < c3) &&
  decide (0 < c9 ∨ 0 < c8 ∨ 0 < c7 ∨ 0 < c6 ∨ 0 < c5 ∨ 0 < c4 ∨ 0 < c3) &&
  baseOutNonneg h

/-! ### Exact Prefix-Sum Shift Lemmas -/

private theorem mul_le_mul_right_nat {a b c : Nat} (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

private theorem getU_shiftHist (h : Hist) (j k t : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    getU (shiftHist h k t) j = getU h j + j * k + tSlope j * t := by
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [getU, shiftHist, tSlope, U1, U2, U3, U4, U5, U6, U7, U8, U9]; omega)

private theorem getL_shiftHist (h : Hist) (j k t : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    getL (shiftHist h k t) j = getL h j + (j - 1) * k + tSlope j * t := by
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [getL, shiftHist, tSlope, L1, L2, L3, L4, L5, L6, L7, L8, L9]; omega)

private theorem getU_shiftE36 (h : Hist) (j t : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    getU (shiftE36 h t) j = getU h j + tSlope j * t := by
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [getU, shiftE36, tSlope, U1, U2, U3, U4, U5, U6, U7, U8, U9]; omega)

private theorem getL_shiftE36 (h : Hist) (j t : Nat) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    getL (shiftE36 h t) j = getL h j + tSlope j * t := by
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [getL, shiftE36, tSlope, L1, L2, L3, L4, L5, L6, L7, L8, L9]; omega)

private theorem min3_le_of_ub5 {h : Hist} {d y target tk tt k t : Nat}
    (hu : 1 ≤ 10 - d - y) (hu9 : 10 - d - y ≤ 9) (hl9 : y + 1 ≤ 9)
    (hchk : chkUB5 h d y target tk tt = true) :
    min3 ((shiftHist h k t).width / 2) (getU (shiftHist h k t) (10 - d - y)) (getL (shiftHist h k t) (y + 1)) ≤
      target + tk * k + tt * t := by
  rw [getU_shiftHist h (10 - d - y) k t hu hu9, getL_shiftHist h (y + 1) k t (by omega) hl9]
  have hy : y + 1 - 1 = y := by omega
  rw [hy]
  unfold chkUB5 at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  unfold min3
  rcases hchk with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have h2' := mul_le_mul_right_nat (c := k) h2
    have h3' := mul_le_mul_right_nat (c := t) h3
    omega
  · have h2' := mul_le_mul_right_nat (c := k) h2
    have h3' := mul_le_mul_right_nat (c := t) h3
    omega

private theorem le_min3_of_wit5 {h : Hist} {d y target tk tt k t : Nat}
    (hu : 1 ≤ 10 - d - y) (hu9 : 10 - d - y ≤ 9) (hl9 : y + 1 ≤ 9)
    (hchk : chkWit5 h d y target tk tt = true) :
    target + tk * k + tt * t ≤
      min3 ((shiftHist h k t).width / 2) (getU (shiftHist h k t) (10 - d - y)) (getL (shiftHist h k t) (y + 1)) := by
  have hm : h.width / 2 + 4 * k + t ≤ (shiftHist h k t).width / 2 := by
    rw [shiftHist_width]; omega
  rw [getU_shiftHist h (10 - d - y) k t hu hu9, getL_shiftHist h (y + 1) k t (by omega) hl9]
  have hy : y + 1 - 1 = y := by omega
  rw [hy]
  unfold chkWit5 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hchk
  have h4' := mul_le_mul_right_nat (c := k) h4
  have h5' := mul_le_mul_right_nat (c := t) h5
  have h6' := mul_le_mul_right_nat (c := k) h6
  have h7' := mul_le_mul_right_nat (c := t) h7
  have h8' := mul_le_mul_right_nat (c := k) h8
  have h9' := mul_le_mul_right_nat (c := t) h9
  unfold min3
  omega

private theorem min3_le_of_ub7 {h : Hist} {d y target tt t : Nat}
    (hu : 1 ≤ 10 - d - y) (hu9 : 10 - d - y ≤ 9) (hl9 : y + 1 ≤ 9)
    (hchk : chkUB7 h d y target tt = true) :
    min3 ((shiftE36 h t).width / 2) (getU (shiftE36 h t) (10 - d - y)) (getL (shiftE36 h t) (y + 1)) ≤
      target + tt * t := by
  have hm : (shiftE36 h t).width / 2 = h.width / 2 + t := by
    rw [shiftE36_width]; omega
  rw [hm, getU_shiftE36 h (10 - d - y) t hu hu9, getL_shiftE36 h (y + 1) t (by omega) hl9]
  unfold chkUB7 at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  unfold min3
  rcases hchk with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have h2' := mul_le_mul_right_nat (c := t) h2; omega
  · have h2' := mul_le_mul_right_nat (c := t) h2; omega
  · have h2' := mul_le_mul_right_nat (c := t) h2; omega

private theorem le_min3_of_wit7 {h : Hist} {d y target tt t : Nat}
    (hu : 1 ≤ 10 - d - y) (hu9 : 10 - d - y ≤ 9) (hl9 : y + 1 ≤ 9)
    (hchk : chkWit7 h d y target tt = true) :
    target + tt * t ≤
      min3 ((shiftE36 h t).width / 2) (getU (shiftE36 h t) (10 - d - y)) (getL (shiftE36 h t) (y + 1)) := by
  have hm : (shiftE36 h t).width / 2 = h.width / 2 + t := by
    rw [shiftE36_width]; omega
  rw [hm, getU_shiftE36 h (10 - d - y) t hu hu9, getL_shiftE36 h (y + 1) t (by omega) hl9]
  unfold chkWit7 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hchk
  have h4' := mul_le_mul_right_nat (c := t) h4
  have h5' := mul_le_mul_right_nat (c := t) h5
  have h6' := mul_le_mul_right_nat (c := t) h6
  unfold min3
  omega

/-- Generic recursive form of `C_d`. -/
def CRec (h : Hist) (d : Nat) : Nat → Nat
  | 0 => min3 (h.width / 2) (getU h (10 - d - 0)) (getL h (0 + 1))
  | n + 1 => max (CRec h d n) (min3 (h.width / 2) (getU h (10 - d - (n + 1))) (getL h ((n + 1) + 1)))

private theorem CRec_le_of_allUB5 {h : Hist} {d target tk tt k t : Nat} (hd1 : 1 ≤ d) :
    ∀ n : Nat, n + d ≤ 9 → allBranchesUB5 h d target tk tt n = true →
      CRec (shiftHist h k t) d n ≤ target + tk * k + tt * t
  | 0, hd, hchk =>
    min3_le_of_ub5 (d := d) (y := 0) (by omega) (by omega) (by omega) hchk
  | n + 1, hd, hchk => by
    unfold allBranchesUB5 at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold CRec
    exact Nat.max_le.mpr
      ⟨CRec_le_of_allUB5 hd1 n (by omega) hchk.2,
       min3_le_of_ub5 (d := d) (y := n + 1) (by omega) (by omega) (by omega) hchk.1⟩

private theorem le_CRec_of_anyWit5 {h : Hist} {d target tk tt k t : Nat} (hd1 : 1 ≤ d) :
    ∀ n : Nat, n + d ≤ 9 → anyBranchWit5 h d target tk tt n = true →
      target + tk * k + tt * t ≤ CRec (shiftHist h k t) d n
  | 0, hd, hchk =>
    le_min3_of_wit5 (d := d) (y := 0) (by omega) (by omega) (by omega) hchk
  | n + 1, hd, hchk => by
    unfold anyBranchWit5 at hchk
    simp only [Bool.or_eq_true] at hchk
    unfold CRec
    rcases hchk with h1 | h2
    · exact Nat.le_trans (le_min3_of_wit5 (d := d) (y := n + 1) (by omega) (by omega) (by omega) h1) (Nat.le_max_right _ _)
    · exact Nat.le_trans (le_CRec_of_anyWit5 hd1 n (by omega) h2) (Nat.le_max_left _ _)

private theorem CRec_le_of_allUB7 {h : Hist} {d target tt t : Nat} (hd1 : 1 ≤ d) :
    ∀ n : Nat, n + d ≤ 9 → allBranchesUB7 h d target tt n = true →
      CRec (shiftE36 h t) d n ≤ target + tt * t
  | 0, hd, hchk =>
    min3_le_of_ub7 (d := d) (y := 0) (by omega) (by omega) (by omega) hchk
  | n + 1, hd, hchk => by
    unfold allBranchesUB7 at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold CRec
    exact Nat.max_le.mpr
      ⟨CRec_le_of_allUB7 hd1 n (by omega) hchk.2,
       min3_le_of_ub7 (d := d) (y := n + 1) (by omega) (by omega) (by omega) hchk.1⟩

private theorem le_CRec_of_anyWit7 {h : Hist} {d target tt t : Nat} (hd1 : 1 ≤ d) :
    ∀ n : Nat, n + d ≤ 9 → anyBranchWit7 h d target tt n = true →
      target + tt * t ≤ CRec (shiftE36 h t) d n
  | 0, hd, hchk =>
    le_min3_of_wit7 (d := d) (y := 0) (by omega) (by omega) (by omega) hchk
  | n + 1, hd, hchk => by
    unfold anyBranchWit7 at hchk
    simp only [Bool.or_eq_true] at hchk
    unfold CRec
    rcases hchk with h1 | h2
    · exact Nat.le_trans (le_min3_of_wit7 (d := d) (y := n + 1) (by omega) (by omega) (by omega) h1) (Nat.le_max_right _ _)
    · exact Nat.le_trans (le_CRec_of_anyWit7 hd1 n (by omega) h2) (Nat.le_max_left _ _)

/-- Exact identity between `C1..C9` and `CRec` by `Nat.max_assoc`. -/
private theorem C9_eq_CRec (h : Hist) : C9 h = CRec h 9 0 := rfl
private theorem C8_eq_CRec (h : Hist) : C8 h = CRec h 8 1 := rfl
private theorem C7_eq_CRec (h : Hist) : C7 h = CRec h 7 2 := by
  dsimp only [C7, CRec, getU, getL]; exact (Nat.max_assoc _ _ _).symm
private theorem C6_eq_CRec (h : Hist) : C6 h = CRec h 6 3 := by
  dsimp only [C6, CRec, getU, getL]; simp only [Nat.max_assoc]
private theorem C5_eq_CRec (h : Hist) : C5 h = CRec h 5 4 := by
  dsimp only [C5, CRec, getU, getL]; simp only [Nat.max_assoc]
private theorem C4_eq_CRec (h : Hist) : C4 h = CRec h 4 5 := by
  dsimp only [C4, CRec, getU, getL]; simp only [Nat.max_assoc]
private theorem C3_eq_CRec (h : Hist) : C3 h = CRec h 3 6 := by
  dsimp only [C3, CRec, getU, getL]; simp only [Nat.max_assoc]
private theorem C2_eq_CRec (h : Hist) : C2 h = CRec h 2 7 := by
  dsimp only [C2, CRec, getU, getL]; simp only [Nat.max_assoc]
private theorem C1_eq_CRec (h : Hist) : C1 h = CRec h 1 8 := by
  dsimp only [C1, CRec, getU, getL]; simp only [Nat.max_assoc]

/-- **Theorem K2a (Universal Affine Renormalization Theorem for `+ k • eNZ + t • e36`).**
For ANY base histogram `h` passing `renormCert5 h = true` with `kapStep h = some h'`,
and for ALL `k, t : Nat`,
`kapStep (shiftHist h k t) = some (shiftHist h' k t)`! -/
theorem kapStep_shift_eNZ_e36 (h h' : Hist) (hstep : kapStep h = some h')
    (hcert : renormCert5 h = true) (k t : Nat) :
    kapStep (shiftHist h k t) = some (shiftHist h' k t) := by
  unfold renormCert5 at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu9, hw9⟩, hu8⟩, hw8⟩, hu7⟩, hw7⟩, hu6⟩, hw6⟩, hu5⟩, hw5⟩,
    hu4⟩, hw4⟩, hu3⟩, hw3⟩, hu2⟩, hw2⟩, hu1⟩, hw1⟩, hmono⟩, hrle2⟩, hsge8⟩, hnn⟩ := hcert
  have e9 : C9 (shiftHist h k t) = C9 h := by
    rw [C9_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 0 (by omega) hu9
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 0 (by omega) hw9; omega
  have e8 : C8 (shiftHist h k t) = C8 h + k := by
    rw [C8_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 1 (by omega) hu8
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 1 (by omega) hw8; omega
  have e7 : C7 (shiftHist h k t) = C7 h + k := by
    rw [C7_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 2 (by omega) hu7
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 2 (by omega) hw7; omega
  have e6 : C6 (shiftHist h k t) = C6 h + 2 * k := by
    rw [C6_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 3 (by omega) hu6
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 3 (by omega) hw6; omega
  have e5 : C5 (shiftHist h k t) = C5 h + 2 * k := by
    rw [C5_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 4 (by omega) hu5
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 4 (by omega) hw5; omega
  have e4 : C4 (shiftHist h k t) = C4 h + 3 * k := by
    rw [C4_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 5 (by omega) hu4
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 5 (by omega) hw4; omega
  have e3 : C3 (shiftHist h k t) = C3 h + 3 * k + t := by
    rw [C3_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 6 (by omega) hu3
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 6 (by omega) hw3; omega
  have e2 : C2 (shiftHist h k t) = C2 h + 4 * k + t := by
    rw [C2_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 7 (by omega) hu2
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 7 (by omega) hw2; omega
  have e1 : C1 (shiftHist h k t) = C1 h + 4 * k + t := by
    rw [C1_eq_CRec]; have a := CRec_le_of_allUB5 (k:=k) (t:=t) (by omega) 8 (by omega) hu1
    have b := le_CRec_of_anyWit5 (k:=k) (t:=t) (by omega) 8 (by omega) hw1; omega
  rw [kapStep_of_C_eq _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl e1 e2 e3 e4 e5 e6 e7 e8 e9]
  unfold kapStep at hstep
  dsimp only at hstep ⊢
  have dc1 : C1 h + 4 * k + t - (C2 h + 4 * k + t) = C1 h - C2 h := by omega
  have dc2 : C2 h + 4 * k + t - (C3 h + 3 * k + t) = (C2 h - C3 h) + k := by omega
  have dc3 : C3 h + 3 * k + t - (C4 h + 3 * k) = (C3 h - C4 h) + t := by omega
  have dc4 : C4 h + 3 * k - (C5 h + 2 * k) = (C4 h - C5 h) + k := by omega
  have dc5 : C5 h + 2 * k - (C6 h + 2 * k) = C5 h - C6 h := by omega
  have dc6 : C6 h + 2 * k - (C7 h + k) = (C6 h - C7 h) + k := by omega
  have dc7 : C7 h + k - (C8 h + k) = C7 h - C8 h := by omega
  have dc8 : C8 h + k - C9 h = (C8 h - C9 h) + k := by omega
  rw [dc1, dc2, dc3, dc4, dc5, dc6, dc7, dc8]
  have hr_eq : minNonzero (C1 h - C2 h) (C2 h - C3 h + k) (C3 h - C4 h + t) (C4 h - C5 h + k)
      (C5 h - C6 h) (C6 h - C7 h + k) (C7 h - C8 h) (C8 h - C9 h + k) (C9 h) =
      minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold minNonzero
    by_cases a1 : C1 h - C2 h > 0
    · simp only [a1, ite_true]
    · simp only [a1, ite_false]
      have a2 : C2 h - C3 h > 0 := by omega
      have a2' : C2 h - C3 h + k > 0 := by omega
      simp only [a2, a2', ite_true]
  have hs_eq : maxNonzero (C1 h - C2 h) (C2 h - C3 h + k) (C3 h - C4 h + t) (C4 h - C5 h + k)
      (C5 h - C6 h) (C6 h - C7 h + k) (C7 h - C8 h) (C8 h - C9 h + k) (C9 h) =
      maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold maxNonzero
    by_cases b9 : C9 h > 0
    · simp only [b9, ite_true]
    · simp only [b9, ite_false]
      have b8 : C8 h - C9 h > 0 := by omega
      have b8' : C8 h - C9 h + k > 0 := by omega
      simp only [b8, b8', ite_true]
  rw [hr_eq, hs_eq]
  have hr_ne0 : minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) ≠ 0 := by
    unfold minNonzero
    by_cases a1 : C1 h - C2 h > 0
    · simp only [a1, ite_true]; omega
    · simp only [a1, ite_false, show C2 h - C3 h > 0 by omega, ite_true]; omega
  have hs_ge8 : 8 ≤ maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold maxNonzero
    by_cases b9 : C9 h > 0
    · simp only [b9, ite_true]; omega
    · simp only [b9, ite_false, show C8 h - C9 h > 0 by omega, ite_true]; omega
  rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hr_ne0 h0))] at hstep ⊢
  have hnot11 : ¬(minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) = 1 ∧
      maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) = 1 ∧
      C1 h - C2 h = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hnot11 h0))] at hstep ⊢
  injection hstep with hh'
  rw [← hh']
  congr 1
  unfold baseOutNonneg at hnn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hnn
  have h2c0 : 2 * ((shiftHist h k t).width / 2 - (C1 h + 4 * k + t)) + (shiftHist h k t).width % 2 =
      2 * (h.width / 2 - C1 h) + h.width % 2 + k := by
    rw [shiftHist_width]; omega
  dsimp only [buildOutput, shiftHist] at h2c0 ⊢
  simp only [Hist.mk.injEq, true_and]
  refine ⟨by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩

/-- **Theorem K2b (Universal Affine Renormalization Theorem for `+ t • e36`).**
For ANY base histogram `h` passing `renormCert7 h = true` with `kapStep h = some h'`,
and for ALL `t : Nat`, `kapStep (shiftE36 h t) = some (shiftE36 h' t)`! -/
theorem kapStep_shift_e36 (h h' : Hist) (hstep : kapStep h = some h')
    (hcert : renormCert7 h = true) (t : Nat) :
    kapStep (shiftE36 h t) = some (shiftE36 h' t) := by
  unfold renormCert7 at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu9, hw9⟩, hu8⟩, hw8⟩, hu7⟩, hw7⟩, hu6⟩, hw6⟩, hu5⟩, hw5⟩,
    hu4⟩, hw4⟩, hu3⟩, hw3⟩, hu2⟩, hw2⟩, hu1⟩, hw1⟩, hmono⟩, hrle3⟩, hsge3⟩, hnn⟩ := hcert
  have e9 : C9 (shiftE36 h t) = C9 h := by
    rw [C9_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 0 (by omega) hu9
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 0 (by omega) hw9; omega
  have e8 : C8 (shiftE36 h t) = C8 h := by
    rw [C8_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 1 (by omega) hu8
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 1 (by omega) hw8; omega
  have e7 : C7 (shiftE36 h t) = C7 h := by
    rw [C7_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 2 (by omega) hu7
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 2 (by omega) hw7; omega
  have e6 : C6 (shiftE36 h t) = C6 h := by
    rw [C6_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 3 (by omega) hu6
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 3 (by omega) hw6; omega
  have e5 : C5 (shiftE36 h t) = C5 h := by
    rw [C5_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 4 (by omega) hu5
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 4 (by omega) hw5; omega
  have e4 : C4 (shiftE36 h t) = C4 h := by
    rw [C4_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 5 (by omega) hu4
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 5 (by omega) hw4; omega
  have e3 : C3 (shiftE36 h t) = C3 h + t := by
    rw [C3_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 6 (by omega) hu3
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 6 (by omega) hw3; omega
  have e2 : C2 (shiftE36 h t) = C2 h + t := by
    rw [C2_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 7 (by omega) hu2
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 7 (by omega) hw2; omega
  have e1 : C1 (shiftE36 h t) = C1 h + t := by
    rw [C1_eq_CRec]; have a := CRec_le_of_allUB7 (t:=t) (by omega) 8 (by omega) hu1
    have b := le_CRec_of_anyWit7 (t:=t) (by omega) 8 (by omega) hw1; omega
  rw [kapStep_of_C_eq _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl e1 e2 e3 e4 e5 e6 e7 e8 e9]
  unfold kapStep at hstep
  dsimp only at hstep ⊢
  have dc1 : C1 h + t - (C2 h + t) = C1 h - C2 h := by omega
  have dc2 : C2 h + t - (C3 h + t) = C2 h - C3 h := by omega
  have dc3 : C3 h + t - C4 h = (C3 h - C4 h) + t := by omega
  rw [dc1, dc2, dc3]
  have hr_eq : minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h + t) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) =
      minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold minNonzero
    by_cases a1 : C1 h - C2 h > 0
    · simp only [a1, ite_true]
    · simp only [a1, ite_false]
      by_cases a2 : C2 h - C3 h > 0
      · simp only [a2, ite_true]
      · simp only [a2, ite_false]
        have a3 : C3 h - C4 h > 0 := by omega
        have a3' : C3 h - C4 h + t > 0 := by omega
        simp only [a3, a3', ite_true]
  have hs_eq : maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h + t) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) =
      maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold maxNonzero
    by_cases b9 : C9 h > 0; · simp only [b9, ite_true]
    simp only [b9, ite_false]
    by_cases b8 : C8 h - C9 h > 0; · simp only [b8, ite_true]
    simp only [b8, ite_false]
    by_cases b7 : C7 h - C8 h > 0; · simp only [b7, ite_true]
    simp only [b7, ite_false]
    by_cases b6 : C6 h - C7 h > 0; · simp only [b6, ite_true]
    simp only [b6, ite_false]
    by_cases b5 : C5 h - C6 h > 0; · simp only [b5, ite_true]
    simp only [b5, ite_false]
    by_cases b4 : C4 h - C5 h > 0; · simp only [b4, ite_true]
    simp only [b4, ite_false]
    have b3 : C3 h - C4 h > 0 := by omega
    have b3' : C3 h - C4 h + t > 0 := by omega
    simp only [b3, b3', ite_true]
  rw [hr_eq, hs_eq]
  have hr_ne0 : minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) ≠ 0 := by
    unfold minNonzero
    by_cases a1 : C1 h - C2 h > 0; · simp only [a1, ite_true]; omega
    simp only [a1, ite_false]
    by_cases a2 : C2 h - C3 h > 0; · simp only [a2, ite_true]; omega
    simp only [a2, ite_false, show C3 h - C4 h > 0 by omega, ite_true]; omega
  have hs_ge3 : 3 ≤ maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) := by
    unfold maxNonzero
    by_cases b9 : C9 h > 0; · simp only [b9, ite_true]; omega
    simp only [b9, ite_false]
    by_cases b8 : C8 h - C9 h > 0; · simp only [b8, ite_true]; omega
    simp only [b8, ite_false]
    by_cases b7 : C7 h - C8 h > 0; · simp only [b7, ite_true]; omega
    simp only [b7, ite_false]
    by_cases b6 : C6 h - C7 h > 0; · simp only [b6, ite_true]; omega
    simp only [b6, ite_false]
    by_cases b5 : C5 h - C6 h > 0; · simp only [b5, ite_true]; omega
    simp only [b5, ite_false]
    by_cases b4 : C4 h - C5 h > 0; · simp only [b4, ite_true]; omega
    simp only [b4, ite_false, show C3 h - C4 h > 0 by omega, ite_true]; omega
  rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hr_ne0 h0))] at hstep ⊢
  have hnot11 : ¬(minNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) = 1 ∧
      maxNonzero (C1 h - C2 h) (C2 h - C3 h) (C3 h - C4 h) (C4 h - C5 h)
      (C5 h - C6 h) (C6 h - C7 h) (C7 h - C8 h) (C8 h - C9 h) (C9 h) = 1 ∧
      C1 h - C2 h = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hnot11 h0))] at hstep ⊢
  injection hstep with hh'
  rw [← hh']
  congr 1
  unfold baseOutNonneg at hnn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hnn
  have h2c0 : 2 * ((shiftE36 h t).width / 2 - (C1 h + t)) + (shiftE36 h t).width % 2 =
      2 * (h.width / 2 - C1 h) + h.width % 2 := by
    rw [shiftE36_width]; omega
  dsimp only [buildOutput, shiftE36] at h2c0 ⊢
  simp only [Hist.mk.injEq, true_and]
  refine ⟨by omega, by omega, by omega⟩

/-! ## Section 2: Structural-Recursion Formal Power Series (`1 / (1 - x^w)`) -/

/-- Structural-recursion multiplication by `1 / (1 - x^w)` (`w > 0`),
reducible directly inside Lean's kernel (`by decide`) with zero well-founded fixpoints! -/
def addWeightAux (w : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, m => f m
  | fuel + 1, m => if m < w then f m else f m + addWeightAux w f fuel (m - w)

def addWeight (w : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  addWeightAux w f n n

private theorem addWeightAux_eq (w : Nat) (hw : 0 < w) (f : Nat → Nat) :
    ∀ fuel m : Nat, m ≤ fuel → addWeightAux w f fuel m = addWeightAux w f m m
  | 0, m, hle => by
    have hm : m = 0 := by omega
    subst hm; rfl
  | fuel + 1, m, hle => by
    cases m with
    | zero =>
      dsimp only [addWeightAux]
      simp only [show (0 : Nat) < w by omega, ite_true]
    | succ m' =>
      dsimp only [addWeightAux]
      by_cases hlt : m' + 1 < w
      · simp only [hlt, ite_true]
      · simp only [hlt, ite_false]
        have h1 := addWeightAux_eq w hw f fuel (m' + 1 - w) (by omega)
        have h2 := addWeightAux_eq w hw f m' (m' + 1 - w) (by omega)
        rw [h1, h2]

/-- Exact fundamental difference identity: `((1 - x^w) * addWeight w f)(n) = f(n)`! -/
theorem addWeight_eq (w : Nat) (hw : 0 < w) (f : Nat → Nat) (n : Nat) :
    (addWeight w f n : Int) - (if n < w then 0 else (addWeight w f (n - w) : Int)) = (f n : Int) := by
  cases n with
  | zero =>
    unfold addWeight addWeightAux
    simp only [show (0 : Nat) < w by omega, ite_true]; omega
  | succ k =>
    unfold addWeight
    dsimp only [addWeightAux]
    by_cases hlt : k + 1 < w
    · simp only [hlt, ite_true]; omega
    · simp only [hlt, ite_false]
      rw [addWeightAux_eq w hw f k (k + 1 - w) (by omega)]
      omega

/-- Convolution of `f : Nat → Int` with `1 - x^w` (zero for negative indices). -/
def mulOneMinus (w : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f n - (if n < w then 0 else f (n - w))

theorem mulOneMinus_addWeight (w : Nat) (hw : 0 < w) (f : Nat → Nat) (n : Nat) :
    mulOneMinus w (fun m => (addWeight w f m : Int)) n = (f n : Int) :=
  addWeight_eq w hw f n

theorem mulOneMinus_comm (w1 w2 : Nat) (f : Nat → Int) (n : Nat) :
    mulOneMinus w1 (mulOneMinus w2 f) n = mulOneMinus w2 (mulOneMinus w1 f) n := by
  dsimp only [mulOneMinus]
  by_cases h1 : n < w1 <;> by_cases h2 : n < w2
  · simp only [h1, h2, ite_true]
  · simp only [h1, h2, ite_true, ite_false, show n - w2 < w1 by omega]; omega
  · simp only [h1, h2, ite_true, ite_false, show n - w1 < w2 by omega]; omega
  · simp only [h1, h2, ite_false]
    by_cases h12 : n < w1 + w2
    · simp only [show n - w1 < w2 by omega, show n - w2 < w1 by omega, ite_true]; omega
    · simp only [show ¬(n - w1 < w2) by omega, show ¬(n - w2 < w1) by omega, ite_false]
      have heq : n - w2 - w1 = n - w1 - w2 := by omega
      rw [heq]; omega

theorem mulOneMinus_add (w : Nat) (f g : Nat → Int) (n : Nat) :
    mulOneMinus w (fun m => f m + g m) n = mulOneMinus w f n + mulOneMinus w g n := by
  dsimp only [mulOneMinus]
  by_cases h : n < w
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]; omega

/-- Kronecker delta series `x^k`. -/
def delta (k n : Nat) : Nat := if n = k then 1 else 0

/-! ## Section 3: Complete OEIS A164736 (All 6 Two-Parameter 5-Cycle Families) -/

/-- Exact cyclic successor on `Fin 5` (definitionally reduces without `%` proof terms). -/
def fin5Next : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩

/-- Base orbit tables for all 6 disjoint 5-cycle families of OEIS A164736. -/
def fiveOrbit : Fin 6 → Fin 5 → Hist
  -- Type 1 (width 11 + 9k + 2t)
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, 1, 1, 1, 2, 2, 1, 1, 1, 1⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, 0, 2, 1, 1, 1, 1, 1, 2, 1⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 2, 0, 2, 1, 1, 2, 1, 0, 2⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨0, 2, 1, 1, 1, 1, 1, 1, 2, 1⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨0, 1, 2, 1, 1, 1, 1, 2, 1, 1⟩
  -- Type 2 (width 13 + 9k + 2t)
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 1, 2, 1, 2, 2, 1, 2, 1, 1⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, 2, 1, 2, 2, 1, 1, 2, 1⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, 1, 1, 2, 1, 1, 2, 1, 1, 2⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨0, 3, 0, 2, 1, 1, 2, 1, 1, 2⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨0, 2, 2, 1, 1, 1, 1, 2, 2, 1⟩
  -- Type 3 (width 13 + 9k + 2t)
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 2, 0, 2, 2, 2, 2, 1, 0, 2⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, 1, 2, 1, 1, 1, 1, 1, 3, 1⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨0, 2, 1, 2, 1, 1, 2, 2, 0, 2⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨0, 2, 1, 1, 2, 2, 1, 1, 2, 1⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨1, 0, 3, 1, 1, 1, 1, 2, 2, 1⟩
  -- Type 4 (width 15 + 9k + 2t)
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, 2, 1, 2, 2, 2, 2, 2, 0, 2⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨1, 1, 2, 1, 2, 2, 1, 1, 3, 1⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨1, 1, 2, 2, 1, 1, 2, 2, 1, 2⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨0, 3, 0, 2, 2, 2, 2, 1, 1, 2⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨1, 1, 3, 1, 1, 1, 1, 2, 3, 1⟩
  -- Type 5 (width 15 + 9k + 2t)
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨0, 2, 2, 1, 2, 2, 1, 2, 2, 1⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨1, 0, 3, 1, 2, 2, 1, 2, 2, 1⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨1, 1, 1, 2, 2, 2, 2, 1, 1, 2⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨1, 2, 1, 2, 1, 1, 2, 1, 2, 2⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨0, 3, 1, 2, 1, 1, 2, 2, 1, 2⟩
  -- Type 6 (width 17 + 9k + 2t)
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨0, 3, 1, 2, 2, 2, 2, 2, 1, 2⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨1, 1, 3, 1, 2, 2, 1, 2, 3, 1⟩
  | ⟨5, _⟩, ⟨2, _⟩ => ⟨1, 1, 2, 2, 2, 2, 2, 2, 1, 2⟩
  | ⟨5, _⟩, ⟨3, _⟩ => ⟨1, 2, 1, 2, 2, 2, 2, 1, 2, 2⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨1, 2, 2, 2, 1, 1, 2, 2, 2, 2⟩

def fiveBaseWidth : Fin 6 → Nat
  | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 13
  | ⟨3, _⟩ => 15 | ⟨4, _⟩ => 15 | ⟨5, _⟩ => 17

/-- The 6 parameterized two-parameter 5-cycle families (`OEIS A164736`). -/
def fiveFam (fam : Fin 6) (k t : Nat) : Hist :=
  shiftHist (fiveOrbit fam ⟨0, by omega⟩) k t

theorem fiveBase_all_step_and_cert :
    ∀ (fam : Fin 6) (j : Fin 5),
      kapStep (fiveOrbit fam j) = some (fiveOrbit fam (fin5Next j)) ∧
      renormCert5 (fiveOrbit fam j) = true ∧
      (fiveOrbit fam j).width = fiveBaseWidth fam := by
  decide

/-- **Theorem K3a (Exact Minimal Period 5 Across All 6 Two-Parameter Families of OEIS A164736).** -/
theorem fiveFam_exact_period5 (fam : Fin 6) (k t : Nat) :
    (fiveFam fam k t).width = fiveBaseWidth fam + 9 * k + 2 * t ∧
    kapIter 5 (fiveFam fam k t) = some (fiveFam fam k t) ∧
    kapIter 1 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
    kapIter 2 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
    kapIter 3 (fiveFam fam k t) ≠ some (fiveFam fam k t) ∧
    kapIter 4 (fiveFam fam k t) ≠ some (fiveFam fam k t) := by
  have stepAt (j : Fin 5) :
      kapStep (shiftHist (fiveOrbit fam j) k t) =
      some (shiftHist (fiveOrbit fam (fin5Next j)) k t) :=
    kapStep_shift_eNZ_e36 _ _ (fiveBase_all_step_and_cert fam j).1 (fiveBase_all_step_and_cert fam j).2.1 k t
  have s0 : kapStep (shiftHist (fiveOrbit fam ⟨0, by omega⟩) k t) = some (shiftHist (fiveOrbit fam ⟨1, by omega⟩) k t) := stepAt ⟨0, by omega⟩
  have s1 : kapStep (shiftHist (fiveOrbit fam ⟨1, by omega⟩) k t) = some (shiftHist (fiveOrbit fam ⟨2, by omega⟩) k t) := stepAt ⟨1, by omega⟩
  have s2 : kapStep (shiftHist (fiveOrbit fam ⟨2, by omega⟩) k t) = some (shiftHist (fiveOrbit fam ⟨3, by omega⟩) k t) := stepAt ⟨2, by omega⟩
  have s3 : kapStep (shiftHist (fiveOrbit fam ⟨3, by omega⟩) k t) = some (shiftHist (fiveOrbit fam ⟨4, by omega⟩) k t) := stepAt ⟨3, by omega⟩
  have s4 : kapStep (shiftHist (fiveOrbit fam ⟨4, by omega⟩) k t) = some (shiftHist (fiveOrbit fam ⟨0, by omega⟩) k t) := stepAt ⟨4, by omega⟩
  have h1 : kapIter 1 (fiveFam fam k t) = some (shiftHist (fiveOrbit fam ⟨1, by omega⟩) k t) := by
    dsimp only [fiveFam, kapIter]; rw [s0]
  have h2 : kapIter 2 (fiveFam fam k t) = some (shiftHist (fiveOrbit fam ⟨2, by omega⟩) k t) := by
    dsimp only [fiveFam, kapIter]; rw [s0]; dsimp only; rw [s1]
  have h3 : kapIter 3 (fiveFam fam k t) = some (shiftHist (fiveOrbit fam ⟨3, by omega⟩) k t) := by
    dsimp only [fiveFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]
  have h4 : kapIter 4 (fiveFam fam k t) = some (shiftHist (fiveOrbit fam ⟨4, by omega⟩) k t) := by
    dsimp only [fiveFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]
  have h5 : kapIter 5 (fiveFam fam k t) = some (fiveFam fam k t) := by
    dsimp only [fiveFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]; dsimp only; rw [s4]
  have hne_base : ∀ (f : Fin 6) (j : Fin 5), j.val ≠ 0 → fiveOrbit f j ≠ fiveOrbit f ⟨0, by omega⟩ := by
    decide
  refine ⟨?_, h5, ?_, ?_, ?_, ?_⟩
  · unfold fiveFam; rw [shiftHist_width, (fiveBase_all_step_and_cert fam ⟨0, by omega⟩).2.2]
  · rw [h1]; intro h; injection h with h'; exact hne_base fam ⟨1, by omega⟩ (by decide) (shiftHist_inj h')
  · rw [h2]; intro h; injection h with h'; exact hne_base fam ⟨2, by omega⟩ (by decide) (shiftHist_inj h')
  · rw [h3]; intro h; injection h with h'; exact hne_base fam ⟨3, by omega⟩ (by decide) (shiftHist_inj h')
  · rw [h4]; intro h; injection h with h'; exact hne_base fam ⟨4, by omega⟩ (by decide) (shiftHist_inj h')

def minNon36 (h : Hist) : Nat :=
  min h.h1 (min h.h2 (min h.h4 (min h.h5 (min h.h7 (min h.h8 h.h9)))))

theorem minNon36_shift (h : Hist) (k t : Nat) :
    minNon36 (shiftHist h k t) = minNon36 h + k := by
  dsimp only [minNon36, shiftHist]; omega

/-- 9-coordinate `(k, t)`-invariant fingerprint separating ALL 30 base states of the 6 five-cycle orbits. -/
structure FP5 where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f4 : Nat
  f5 : Nat
  f7 : Nat
  f8 : Nat
  f9 : Nat
  d36 : Int
  deriving DecidableEq

def fp5 (h : Hist) : FP5 :=
  let u := minNon36 h
  ⟨h.h0, h.h1 - u, h.h2 - u, h.h4 - u, h.h5 - u, h.h7 - u, h.h8 - u, h.h9 - u, (h.h3 : Int) - (h.h6 : Int)⟩

theorem fp5_shift (h : Hist) (k t : Nat) : fp5 (shiftHist h k t) = fp5 h := by
  unfold fp5
  rw [minNon36_shift]
  dsimp only [shiftHist]
  simp only [FP5.mk.injEq, true_and]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem fiveOrbit_fp5_inj :
    ∀ (f1 f2 : Fin 6) (j1 j2 : Fin 5),
      fp5 (fiveOrbit f1 j1) = fp5 (fiveOrbit f2 j2) → f1 = f2 ∧ j1 = j2 := by
  decide

/-- **Theorem K3b (Complete Orbit Disjointness & Injectivity of All 6 Five-Cycle Families).** -/
theorem fiveFam_complete_orbit_disjointness (f1 f2 : Fin 6) (j1 j2 : Fin 5) (k1 t1 k2 t2 : Nat)
    (heq : shiftHist (fiveOrbit f1 j1) k1 t1 = shiftHist (fiveOrbit f2 j2) k2 t2) :
    f1 = f2 ∧ j1 = j2 ∧ k1 = k2 ∧ t1 = t2 := by
  have hfp : fp5 (fiveOrbit f1 j1) = fp5 (fiveOrbit f2 j2) := by
    have := congrArg fp5 heq
    rw [fp5_shift, fp5_shift] at this
    exact this
  obtain ⟨hf, hj⟩ := fiveOrbit_fp5_inj f1 f2 j1 j2 hfp
  subst hf; subst hj
  have hk : k1 = k2 := by
    have := congrArg minNon36 heq
    rw [minNon36_shift, minNon36_shift] at this; omega
  subst hk
  have ht : t1 = t2 := by
    have := congrArg Hist.width heq
    rw [shiftHist_width, shiftHist_width] at this; omega
  exact ⟨rfl, rfl, rfl, ht⟩

def seed5 (n : Nat) : Nat :=
  delta 11 n + 2 * delta 13 n + 2 * delta 15 n + delta 17 n

/-- Exact count `F5(n)` of 5-cycles across the 6 families of OEIS A164736 at digit-width `n`. -/
def F5 (n : Nat) : Nat :=
  addWeight 9 (addWeight 2 seed5) n

def N5_red (n : Nat) : Int :=
  if n = 11 then 1 else if n = 12 then -1 else if n = 13 then 2
  else if n = 14 then -1 else if n = 15 then 1 else 0

def shiftAt (f : Nat → Int) (n k : Nat) : Int :=
  if n < k then 0 else f (n - k)

def D5_red_apply (f : Nat → Int) (n : Nat) : Int :=
  shiftAt f n 0 - shiftAt f n 1 - shiftAt f n 2 + 2 * shiftAt f n 3
  - shiftAt f n 4 - shiftAt f n 5 + 2 * shiftAt f n 6
  - shiftAt f n 7 - shiftAt f n 8 + shiftAt f n 9

/-- **Theorem K3c (Exact Generating Function & Chai Wah Wu Order-9 Recurrence for OEIS A164736).** -/
theorem F5_gf_identity (n : Nat) :
    mulOneMinus 2 (mulOneMinus 9 (fun m => (F5 m : Int))) n = (seed5 n : Int) := by
  have h1 : ∀ m, mulOneMinus 9 (fun r => (F5 r : Int)) m = (addWeight 2 seed5 m : Int) :=
    fun m => mulOneMinus_addWeight 9 (by omega) (addWeight 2 seed5) m
  have hfun : mulOneMinus 9 (fun r => (F5 r : Int)) = fun m => (addWeight 2 seed5 m : Int) :=
    funext h1
  rw [hfun]
  exact mulOneMinus_addWeight 2 (by omega) seed5 n

theorem F5_reduced_gf_identity (n : Nat) :
    D5_red_apply (fun m => (F5 m : Int)) n = N5_red n := by
  let g : Nat → Int := fun m => D5_red_apply (fun r => (F5 r : Int)) m - N5_red m
  have hg_sum : ∀ m : Nat, g m + shiftAt g m 1 + shiftAt g m 2 = 0 := by
    intro m
    have hgf := F5_gf_identity m
    have hpoly : D5_red_apply (fun r => (F5 r : Int)) m +
        shiftAt (D5_red_apply (fun r => (F5 r : Int))) m 1 +
        shiftAt (D5_red_apply (fun r => (F5 r : Int))) m 2 =
        mulOneMinus 2 (mulOneMinus 9 (fun r => (F5 r : Int))) m := by
      unfold D5_red_apply mulOneMinus shiftAt
      by_cases h1 : m < 1
      · have hm : m = 0 := by omega
        subst hm; simp
      · by_cases h2 : m < 2
        · have hm : m = 1 := by omega
          subst hm; simp
        · by_cases h3 : m < 3
          · have hm : m = 2 := by omega
            subst hm; simp; omega
          · by_cases h4 : m < 4
            · have hm : m = 3 := by omega
              subst hm; simp; omega
            · by_cases h5 : m < 5
              · have hm : m = 4 := by omega
                subst hm; simp; omega
              · by_cases h6 : m < 6
                · have hm : m = 5 := by omega
                  subst hm; simp; omega
                · by_cases h7 : m < 7
                  · have hm : m = 6 := by omega
                    subst hm; simp; omega
                  · by_cases h8 : m < 8
                    · have hm : m = 7 := by omega
                      subst hm; simp; omega
                    · by_cases h9 : m < 9
                      · have hm : m = 8 := by omega
                        subst hm; simp; omega
                      · by_cases h10 : m < 10
                        · have hm : m = 9 := by omega
                          subst hm; simp; omega
                        · by_cases h11 : m < 11
                          · have hm : m = 10 := by omega
                            subst hm; simp; omega
                          · simp only [show ¬(m < 1) by omega, show ¬(m < 2) by omega,
                              show ¬(m < 3) by omega, show ¬(m < 4) by omega,
                              show ¬(m < 5) by omega, show ¬(m < 6) by omega,
                              show ¬(m < 7) by omega, show ¬(m < 8) by omega,
                              show ¬(m < 9) by omega, ite_false,
                              show ¬(m - 1 < 0) by omega, show ¬(m - 1 < 1) by omega,
                              show ¬(m - 1 < 2) by omega, show ¬(m - 1 < 3) by omega,
                              show ¬(m - 1 < 4) by omega, show ¬(m - 1 < 5) by omega,
                              show ¬(m - 1 < 6) by omega, show ¬(m - 1 < 7) by omega,
                              show ¬(m - 1 < 8) by omega, show ¬(m - 1 < 9) by omega,
                              show ¬(m - 2 < 0) by omega, show ¬(m - 2 < 1) by omega,
                              show ¬(m - 2 < 2) by omega, show ¬(m - 2 < 3) by omega,
                              show ¬(m - 2 < 4) by omega, show ¬(m - 2 < 5) by omega,
                              show ¬(m - 2 < 6) by omega, show ¬(m - 2 < 7) by omega,
                              show ¬(m - 2 < 8) by omega, show ¬(m - 2 < 9) by omega,
                              show ¬(m < 0) by omega, Nat.sub_zero]
                            have a1 : m - 1 - 1 = m - 2 := by omega
                            have a2 : m - 1 - 2 = m - 3 := by omega
                            have a3 : m - 1 - 3 = m - 4 := by omega
                            have a4 : m - 1 - 4 = m - 5 := by omega
                            have a5 : m - 1 - 5 = m - 6 := by omega
                            have a6 : m - 1 - 6 = m - 7 := by omega
                            have a7 : m - 1 - 7 = m - 8 := by omega
                            have a8 : m - 1 - 8 = m - 9 := by omega
                            have a9 : m - 1 - 9 = m - 10 := by omega
                            have b1 : m - 2 - 1 = m - 3 := by omega
                            have b2 : m - 2 - 2 = m - 4 := by omega
                            have b3 : m - 2 - 3 = m - 5 := by omega
                            have b4 : m - 2 - 4 = m - 6 := by omega
                            have b5 : m - 2 - 5 = m - 7 := by omega
                            have b6 : m - 2 - 6 = m - 8 := by omega
                            have b7 : m - 2 - 7 = m - 9 := by omega
                            have b8 : m - 2 - 8 = m - 10 := by omega
                            have b9 : m - 2 - 9 = m - 11 := by omega
                            rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
                            omega
    have hnum : N5_red m + shiftAt N5_red m 1 + shiftAt N5_red m 2 = (seed5 m : Int) := by
      unfold N5_red seed5 delta shiftAt
      by_cases hm : m ≤ 18
      · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
               m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [show ¬(m < 1) by omega, show ¬(m < 2) by omega,
          show ¬(m = 11) by omega, show ¬(m = 12) by omega, show ¬(m = 13) by omega,
          show ¬(m = 14) by omega, show ¬(m = 15) by omega, show ¬(m = 17) by omega,
          show ¬(m - 1 = 11) by omega, show ¬(m - 1 = 12) by omega, show ¬(m - 1 = 13) by omega,
          show ¬(m - 1 = 14) by omega, show ¬(m - 1 = 15) by omega,
          show ¬(m - 2 = 11) by omega, show ¬(m - 2 = 12) by omega, show ¬(m - 2 = 13) by omega,
          show ¬(m - 2 = 14) by omega, show ¬(m - 2 = 15) by omega, ite_false]
        omega
    change D5_red_apply (fun r => (F5 r : Int)) m - N5_red m +
      shiftAt (fun r => D5_red_apply (fun s => (F5 s : Int)) r - N5_red r) m 1 +
      shiftAt (fun r => D5_red_apply (fun s => (F5 s : Int)) r - N5_red r) m 2 = 0
    have hs1 : shiftAt (fun r => D5_red_apply (fun s => (F5 s : Int)) r - N5_red r) m 1 =
        shiftAt (D5_red_apply (fun s => (F5 s : Int))) m 1 - shiftAt N5_red m 1 := by
      dsimp only [shiftAt]; by_cases h : m < 1 <;> simp only [h, ite_true, ite_false] <;> omega
    have hs2 : shiftAt (fun r => D5_red_apply (fun s => (F5 s : Int)) r - N5_red r) m 2 =
        shiftAt (D5_red_apply (fun s => (F5 s : Int))) m 2 - shiftAt N5_red m 2 := by
      dsimp only [shiftAt]; by_cases h : m < 2 <;> simp only [h, ite_true, ite_false] <;> omega
    rw [hs1, hs2]; omega
  have hg0 : ∀ m : Nat, g m = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have hs := hg_sum m
      unfold shiftAt at hs
      by_cases h1 : m < 1
      · have h2 : m < 2 := by omega
        simp only [h1, h2, ite_true] at hs; omega
      · by_cases h2 : m < 2
        · simp only [h1, h2, ite_true, ite_false] at hs
          rw [ih (m - 1) (by omega)] at hs; omega
        · simp only [h1, h2, ite_false] at hs
          rw [ih (m - 1) (by omega), ih (m - 2) (by omega)] at hs; omega
  have := hg0 n
  dsimp only [g] at this
  omega

theorem F5_chai_wah_wu_order9_recurrence (n : Nat) (hn : 16 ≤ n) :
    (F5 n : Int) = (F5 (n - 1) : Int) + (F5 (n - 2) : Int) - 2 * (F5 (n - 3) : Int) +
      (F5 (n - 4) : Int) + (F5 (n - 5) : Int) - 2 * (F5 (n - 6) : Int) +
      (F5 (n - 7) : Int) + (F5 (n - 8) : Int) - (F5 (n - 9) : Int) := by
  have h := F5_reduced_gf_identity n
  unfold D5_red_apply N5_red shiftAt at h
  simp only [show ¬(n < 0) by omega, show ¬(n < 1) by omega, show ¬(n < 2) by omega,
    show ¬(n < 3) by omega, show ¬(n < 4) by omega, show ¬(n < 5) by omega,
    show ¬(n < 6) by omega, show ¬(n < 7) by omega, show ¬(n < 8) by omega,
    show ¬(n < 9) by omega, show ¬(n = 11) by omega, show ¬(n = 12) by omega,
    show ¬(n = 13) by omega, show ¬(n = 14) by omega, show ¬(n = 15) by omega,
    ite_false, Nat.sub_zero] at h
  omega

theorem F5_initial_values_match_A164736 :
    [F5 1, F5 2, F5 3, F5 4, F5 5, F5 6, F5 7, F5 8, F5 9, F5 10,
     F5 11, F5 12, F5 13, F5 14, F5 15, F5 16, F5 17, F5 18, F5 19, F5 20,
     F5 21, F5 22, F5 23, F5 24, F5 25] =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 3, 0, 5, 0, 6, 0, 6, 1,
     6, 3, 6, 5, 6] := by
  decide

/-! ## Section 4: Complete OEIS A164735 (Unbalanced & Balanced 3-Cycle Families) -/

/-- Fast O(1) `C_d` evaluator helper for arbitrary target `T` given upper bounds on every branch and one witness. -/
private theorem min3_le_left (a b c : Nat) : min3 a b c ≤ a := by unfold min3; omega
private theorem min3_ge_of {a b c t : Nat} (h1 : t ≤ a) (h2 : t ≤ b) (h3 : t ≤ c) : t ≤ min3 a b c := by
  unfold min3; omega

/-- The 3 states of the exact unbalanced 3-cycle family (`width = 8 + 2(a+b+c)`),
which `wiki.lefttosolve.com` falsely collided with balanced 3-cycles at char 1,086. -/
def unbal3_s0 (a b c : Nat) : Hist := ⟨1, a, 0, b + 1, c + 2, c + 1, b + 2, 0, a + 1, 0⟩
def unbal3_s1 (a b c : Nat) : Hist := ⟨1, c, a + 2, b + 1, 0, 0, b + 1, a + 1, c + 2, 0⟩
def unbal3_s2 (a b c : Nat) : Hist := ⟨0, 0, c + 2, b + 1, a + 1, a + 1, b + 2, c, 1, 0⟩

theorem unbal3_s0_width (a b c : Nat) : (unbal3_s0 a b c).width = 8 + 2 * (a + b + c) := by
  dsimp only [unbal3_s0, Hist.width]; omega

theorem unbal3_step0 (a b c : Nat) : kapStep (unbal3_s0 a b c) = some (unbal3_s1 a b c) := by
  let h := unbal3_s0 a b c
  have hm : h.width / 2 = 4 + a + b + c := by dsimp [h, unbal3_s0, Hist.width]; omega
  have hp : h.width % 2 = 0 := by dsimp [h, unbal3_s0, Hist.width]; omega
  have e9 : C9 h = 0 := by dsimp [C9, h, unbal3_s0, min3, U1, L1, Hist.width]; omega
  have e8 : C8 h = 1 := by dsimp [C8, h, unbal3_s0, min3, U1, U2, L1, L2, Hist.width]; omega
  have e7 : C7 h = 1 + a := by dsimp [C7, h, unbal3_s0, min3, U1, U2, U3, L1, L2, L3, Hist.width]; omega
  have e6 : C6 h = 1 + a := by dsimp [C6, h, unbal3_s0, min3, U1, U2, U3, U4, L1, L2, L3, L4, Hist.width]; omega
  have e5 : C5 h = 1 + a := by
    apply Nat.le_antisymm
    · dsimp only [C5]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U1]; omega)⟩⟩⟩⟩
    · dsimp only [C5]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s0, U3]; omega) (by dsimp [h, unbal3_s0, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e4 : C4 h = 1 + a := by
    apply Nat.le_antisymm
    · dsimp only [C4]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U1]; omega)⟩⟩⟩⟩⟩
    · dsimp only [C4]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s0, U4]; omega) (by dsimp [h, unbal3_s0, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e3 : C3 h = 2 + a + b := by
    apply Nat.le_antisymm
    · dsimp only [C3]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U1]; omega)⟩⟩⟩⟩⟩⟩
    · dsimp only [C3]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s0, U4]; omega) (by dsimp [h, unbal3_s0, L4]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have e2 : C2 h = 3 + a + b := by
    apply Nat.le_antisymm
    · dsimp only [C2]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s0, L4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s0, U1]; omega)⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C2]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s0, U4]; omega) (by dsimp [h, unbal3_s0, L5]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have e1 : C1 h = 4 + a + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C1]; rw [hm]
      exact Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _, min3_le_left _ _ _⟩⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C1]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s0, U5]; omega) (by dsimp [h, unbal3_s0, L5]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  rw [kapStep_of_C_eq h _ _ _ _ _ _ _ _ _ _ _ hm hp e1 e2 e3 e4 e5 e6 e7 e8 e9]
  dsimp only
  have hc1 : 4 + a + b + c - (3 + a + b) = c + 1 := by omega
  have hc2 : 3 + a + b - (2 + a + b) = 1 := by omega
  have hc3 : 2 + a + b - (1 + a) = b + 1 := by omega
  have hc4 : 1 + a - (1 + a) = 0 := by omega
  have hc7 : 1 + a - 1 = a := by omega
  have hc8 : 1 - 0 = 1 := by omega
  have hc0 : 4 + a + b + c - (4 + a + b + c) = 0 := by omega
  rw [hc1, hc2, hc3, hc4, hc7, hc8, hc0]
  have hr : minNonzero (c + 1) 1 (b + 1) 0 0 0 a 1 0 = 1 := by
    unfold minNonzero; simp only [show c + 1 > 0 by omega, ite_true]
  have hs : maxNonzero (c + 1) 1 (b + 1) 0 0 0 a 1 0 = 8 := by
    unfold maxNonzero; simp only [show ¬((0 : Nat) > 0) by omega, show (1 : Nat) > 0 by omega, ite_false, ite_true]
  rw [hr, hs]
  have h1 : ¬((1 : Nat) = 0) := by omega
  have h2 : ¬((1 : Nat) = 1 ∧ (8 : Nat) = 1 ∧ c + 1 = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]
  congr 1; dsimp [buildOutput, adjRS, unbal3_s1]; simp only [Hist.mk.injEq]
  refine ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega⟩

theorem unbal3_step1 (a b c : Nat) : kapStep (unbal3_s1 a b c) = some (unbal3_s2 a b c) := by
  let h := unbal3_s1 a b c
  have hm : h.width / 2 = 4 + a + b + c := by dsimp [h, unbal3_s1, Hist.width]; omega
  have hp : h.width % 2 = 0 := by dsimp [h, unbal3_s1, Hist.width]; omega
  have e9 : C9 h = 0 := by dsimp [C9, h, unbal3_s1, min3, U1, L1, Hist.width]; omega
  have e8 : C8 h = 1 := by dsimp [C8, h, unbal3_s1, min3, U1, U2, L1, L2, Hist.width]; omega
  have e7 : C7 h = 1 + c := by dsimp [C7, h, unbal3_s1, min3, U1, U2, U3, L1, L2, L3, Hist.width]; omega
  have e6 : C6 h = 2 + c := by dsimp [C6, h, unbal3_s1, min3, U1, U2, U3, U4, L1, L2, L3, L4, Hist.width]; omega
  have e5 : C5 h = 3 + a + c := by
    apply Nat.le_antisymm
    · dsimp only [C5]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s1, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s1, U1]; omega)⟩⟩⟩⟩
    · dsimp only [C5]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s1, U3]; omega) (by dsimp [h, unbal3_s1, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e4 : C4 h = 3 + a + c := by
    apply Nat.le_antisymm
    · dsimp only [C4]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s1, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s1, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s1, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s1, U1]; omega)⟩⟩⟩⟩⟩
    · dsimp only [C4]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s1, U4]; omega) (by dsimp [h, unbal3_s1, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e3 : C3 h = 4 + a + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C3]; rw [hm]
      exact Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _, min3_le_left _ _ _⟩⟩⟩⟩⟩⟩
    · dsimp only [C3]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s1, U4]; omega) (by dsimp [h, unbal3_s1, L4]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have e2 : C2 h = 4 + a + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C2]; rw [hm]
      exact Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, min3_le_left _ _ _⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C2]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s1, U5]; omega) (by dsimp [h, unbal3_s1, L4]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have e1 : C1 h = 4 + a + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C1]; rw [hm]
      exact Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _, min3_le_left _ _ _⟩⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C1]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s1, U5]; omega) (by dsimp [h, unbal3_s1, L5]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  rw [kapStep_of_C_eq h _ _ _ _ _ _ _ _ _ _ _ hm hp e1 e2 e3 e4 e5 e6 e7 e8 e9]
  dsimp only
  have hc1 : 4 + a + b + c - (4 + a + b + c) = 0 := by omega
  have hc3 : 4 + a + b + c - (3 + a + c) = b + 1 := by omega
  have hc4 : 3 + a + c - (3 + a + c) = 0 := by omega
  have hc5 : 3 + a + c - (2 + c) = a + 1 := by omega
  have hc6 : 2 + c - (1 + c) = 1 := by omega
  have hc7 : 1 + c - 1 = c := by omega
  have hc8 : 1 - 0 = 1 := by omega
  rw [hc1, hc3, hc4, hc5, hc6, hc7, hc8]
  have hr : minNonzero 0 0 (b + 1) 0 (a + 1) 1 c 1 0 = 3 := by
    unfold minNonzero; simp only [show ¬((0 : Nat) > 0) by omega, show b + 1 > 0 by omega, ite_false, ite_true]
  have hs : maxNonzero 0 0 (b + 1) 0 (a + 1) 1 c 1 0 = 8 := by
    unfold maxNonzero; simp only [show ¬((0 : Nat) > 0) by omega, show (1 : Nat) > 0 by omega, ite_false, ite_true]
  rw [hr, hs]
  have h1 : ¬((3 : Nat) = 0) := by omega
  have h2 : ¬((3 : Nat) = 1 ∧ (8 : Nat) = 1 ∧ (0 : Nat) = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]
  congr 1; dsimp [buildOutput, adjRS, unbal3_s2]; simp only [Hist.mk.injEq]
  refine ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega⟩

theorem unbal3_step2 (a b c : Nat) : kapStep (unbal3_s2 a b c) = some (unbal3_s0 a b c) := by
  let h := unbal3_s2 a b c
  have hm : h.width / 2 = 4 + a + b + c := by dsimp [h, unbal3_s2, Hist.width]; omega
  have hp : h.width % 2 = 0 := by dsimp [h, unbal3_s2, Hist.width]; omega
  have e9 : C9 h = 0 := by dsimp [C9, h, unbal3_s2, min3, U1, L1, Hist.width]; omega
  have e8 : C8 h = 0 := by dsimp [C8, h, unbal3_s2, min3, U1, U2, L1, L2, Hist.width]; omega
  have e7 : C7 h = 0 := by dsimp [C7, h, unbal3_s2, min3, U1, U2, U3, L1, L2, L3, Hist.width]; omega
  have e6 : C6 h = 1 := by dsimp [C6, h, unbal3_s2, min3, U1, U2, U3, U4, L1, L2, L3, L4, Hist.width]; omega
  have e5 : C5 h = 1 + c := by
    apply Nat.le_antisymm
    · dsimp only [C5]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U1]; omega)⟩⟩⟩⟩
    · dsimp only [C5]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s2, U3]; omega) (by dsimp [h, unbal3_s2, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e4 : C4 h = 2 + c := by
    apply Nat.le_antisymm
    · dsimp only [C4]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U1]; omega)⟩⟩⟩⟩⟩
    · dsimp only [C4]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s2, U4]; omega) (by dsimp [h, unbal3_s2, L3]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have e3 : C3 h = 3 + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C3]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U1]; omega)⟩⟩⟩⟩⟩⟩
    · dsimp only [C3]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s2, U4]; omega) (by dsimp [h, unbal3_s2, L4]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have e2 : C2 h = 3 + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C2]; rw [hm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L1]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L2]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_right _ _ _) (by dsimp [h, unbal3_s2, L4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U4]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U3]; omega),
        Nat.max_le.mpr ⟨Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U2]; omega),
          Nat.le_trans (min3_le_mid _ _ _) (by dsimp [h, unbal3_s2, U1]; omega)⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C2]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s2, U4]; omega) (by dsimp [h, unbal3_s2, L5]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have e1 : C1 h = 4 + a + b + c := by
    apply Nat.le_antisymm
    · dsimp only [C1]; rw [hm]
      exact Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _,
        Nat.max_le.mpr ⟨min3_le_left _ _ _, Nat.max_le.mpr ⟨min3_le_left _ _ _, min3_le_left _ _ _⟩⟩⟩⟩⟩⟩⟩⟩
    · dsimp only [C1]; rw [hm]
      exact Nat.le_trans (min3_ge_of (by omega) (by dsimp [h, unbal3_s2, U5]; omega) (by dsimp [h, unbal3_s2, L5]; omega))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  rw [kapStep_of_C_eq h _ _ _ _ _ _ _ _ _ _ _ hm hp e1 e2 e3 e4 e5 e6 e7 e8 e9]
  dsimp only
  have hc1 : 4 + a + b + c - (3 + b + c) = a + 1 := by omega
  have hc2 : 3 + b + c - (3 + b + c) = 0 := by omega
  have hc3 : 3 + b + c - (2 + c) = b + 1 := by omega
  have hc4 : 2 + c - (1 + c) = 1 := by omega
  have hc5 : 1 + c - 1 = c := by omega
  have hc6 : 1 - 0 = 1 := by omega
  have hc7 : (0 : Nat) - 0 = 0 := rfl
  have hc0 : 4 + a + b + c - (4 + a + b + c) = 0 := by omega
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc0]
  have hr : minNonzero (a + 1) 0 (b + 1) 1 c 1 0 0 0 = 1 := by
    unfold minNonzero; simp only [show a + 1 > 0 by omega, ite_true]
  have hs : maxNonzero (a + 1) 0 (b + 1) 1 c 1 0 0 0 = 6 := by
    unfold maxNonzero; simp only [show ¬((0 : Nat) > 0) by omega, show (1 : Nat) > 0 by omega, ite_false, ite_true]
  rw [hr, hs]
  have h1 : ¬((1 : Nat) = 0) := by omega
  have h2 : ¬((1 : Nat) = 1 ∧ (6 : Nat) = 1 ∧ a + 1 = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h => False.elim (h2 h))]
  congr 1; dsimp [buildOutput, adjRS, unbal3_s0]; simp only [Hist.mk.injEq]
  refine ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
          by first | trivial | omega⟩

/-- **Theorem K4a (Complete Unbalanced 3-Cycle Family of OEIS A164735).** -/
theorem unbal3_exact_period3 (a b c : Nat) :
    (unbal3_s0 a b c).width = 8 + 2 * (a + b + c) ∧
    ¬isBalanced (unbal3_s0 a b c) ∧
    kapIter 3 (unbal3_s0 a b c) = some (unbal3_s0 a b c) ∧
    kapIter 1 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c) ∧
    kapIter 2 (unbal3_s0 a b c) ≠ some (unbal3_s0 a b c) := by
  have h0 := unbal3_step0 a b c
  have h1 := unbal3_step1 a b c
  have h2 := unbal3_step2 a b c
  refine ⟨unbal3_s0_width a b c, ?_, ?_, ?_, ?_⟩
  · intro hb; unfold isBalanced unbal3_s0 at hb; dsimp only at hb; omega
  · dsimp only [kapIter]; rw [h0]; dsimp only; rw [h1]; dsimp only; rw [h2]
  · dsimp only [kapIter]; rw [h0]; intro h; injection h with h'
    simp only [unbal3_s1, unbal3_s0, Hist.mk.injEq] at h'; omega
  · dsimp only [kapIter]; rw [h0]; dsimp only; rw [h1]; intro h; injection h with h'
    simp only [unbal3_s2, unbal3_s0, Hist.mk.injEq] at h'; omega

theorem unbal3_orbit_disjoint (a1 b1 c1 a2 b2 c2 : Nat) (j1 j2 : Fin 3)
    (heq : (match j1 with | ⟨0, _⟩ => unbal3_s0 a1 b1 c1 | ⟨1, _⟩ => unbal3_s1 a1 b1 c1 | ⟨2, _⟩ => unbal3_s2 a1 b1 c1) =
           (match j2 with | ⟨0, _⟩ => unbal3_s0 a2 b2 c2 | ⟨1, _⟩ => unbal3_s1 a2 b2 c2 | ⟨2, _⟩ => unbal3_s2 a2 b2 c2)) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ j1 = j2 := by
  match j1, j2 with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [unbal3_s0, Hist.mk.injEq] at heq; refine ⟨by omega, by omega, by omega, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [unbal3_s1, Hist.mk.injEq] at heq; refine ⟨by omega, by omega, by omega, rfl⟩
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [unbal3_s2, Hist.mk.injEq] at heq; refine ⟨by omega, by omega, by omega, rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [unbal3_s0, unbal3_s1, unbal3_s2, Hist.mk.injEq] at heq; omega

/-- Canonical 6-parameter representative of EVERY balanced 3-cycle (`d1 < d4 ∧ d1 ≤ d2`,
weight `10 + 9k + 6m + 2*(r0 + r3 + p + q)`). -/
def bal3Canon (r0 m p r3 q k : Nat) : Hist :=
  balancedHist (1 + r0) (1 + m) (1 + m + p) r3 (2 + m + q) k

theorem bal3Canon_width (r0 m p r3 q k : Nat) :
    (bal3Canon r0 m p r3 q k).width = 10 + 9 * k + 6 * m + 2 * (r0 + r3 + p + q) := by
  unfold bal3Canon; rw [balancedHist_width]; omega

/-- **Theorem K4b (Complete Balanced 3-Cycle Canonical Family of OEIS A164735).** -/
theorem bal3Canon_exact_period3 (r0 m p r3 q k : Nat) :
    isBalanced (bal3Canon r0 m p r3 q k) ∧
    kapIter 3 (bal3Canon r0 m p r3 q k) = some (bal3Canon r0 m p r3 q k) ∧
    kapIter 1 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k) ∧
    kapIter 2 (bal3Canon r0 m p r3 q k) ≠ some (bal3Canon r0 m p r3 q k) := by
  have s0 := kapStep_balancedHist (1 + r0) (1 + m) (1 + m + p) r3 (2 + m + q) k (by omega) (by omega)
  have s1 := kapStep_balancedHist (1 + r0) (2 + m + q) (1 + m) r3 (1 + m + p) k (by omega) (by omega)
  have s2 := kapStep_balancedHist (1 + r0) (1 + m + p) (2 + m + q) r3 (1 + m) k (by omega) (by omega)
  refine ⟨balancedHist_isBalanced _ _ _ _ _ _, ?_, ?_, ?_⟩
  · dsimp only [bal3Canon, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]
  · dsimp only [bal3Canon, kapIter]; rw [s0]; intro h; injection h with h'
    simp only [balancedHist, Hist.mk.injEq] at h'; omega
  · dsimp only [bal3Canon, kapIter]; rw [s0]; dsimp only; rw [s1]; intro h; injection h with h'
    simp only [balancedHist, Hist.mk.injEq] at h'; omega

theorem bal3_exists_unique_canon (d0 d1 d2 d3 d4 k : Nat)
    (h0 : 1 ≤ d0) (h1 : 1 ≤ d1) (h2 : 1 ≤ d2) (h4 : 1 ≤ d4) (hnc : ¬(d1 = d2 ∧ d2 = d4)) :
    ∃ r0 m p r3 q : Nat,
      (bal3Canon r0 m p r3 q k = balancedHist d0 d1 d2 d3 d4 k ∨
       bal3Canon r0 m p r3 q k = balancedHist d0 d4 d1 d3 d2 k ∨
       bal3Canon r0 m p r3 q k = balancedHist d0 d2 d4 d3 d1 k) := by
  by_cases a1 : d1 < d4
  · by_cases a2 : d1 ≤ d2
    · exact ⟨d0 - 1, d1 - 1, d2 - d1, d3, d4 - d1 - 1, Or.inl (by
        clear hnc; unfold bal3Canon balancedHist; simp only [Hist.mk.injEq, true_and]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
    · exact ⟨d0 - 1, d2 - 1, d4 - d2, d3, d1 - d2 - 1, Or.inr (Or.inr (by
        clear hnc; unfold bal3Canon balancedHist; simp only [Hist.mk.injEq, true_and]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))⟩
  · by_cases b1 : d4 < d2
    · exact ⟨d0 - 1, d4 - 1, d1 - d4, d3, d2 - d4 - 1, Or.inr (Or.inl (by
        clear hnc; unfold bal3Canon balancedHist; simp only [Hist.mk.injEq, true_and]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))⟩
    · have hne : d2 ≠ d1 := by
        intro heq
        exact hnc ⟨heq.symm, by omega⟩
      have hc1 : d2 < d1 := by clear hnc; omega
      have hc2 : d2 ≤ d4 := by clear hnc; omega
      exact ⟨d0 - 1, d2 - 1, d4 - d2, d3, d1 - d2 - 1, Or.inr (Or.inr (by
        clear hnc
        unfold bal3Canon balancedHist; simp only [Hist.mk.injEq, true_and]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))⟩

theorem bal3Canon_orbit_disjoint (r0 m p r3 q k r0' m' p' r3' q' k' : Nat)
    (j : Fin 3)
    (heq : bal3Canon r0 m p r3 q k =
      (match j with
       | ⟨0, _⟩ => balancedHist (1 + r0') (1 + m') (1 + m' + p') r3' (2 + m' + q') k'
       | ⟨1, _⟩ => balancedHist (1 + r0') (2 + m' + q') (1 + m') r3' (1 + m' + p') k'
       | ⟨2, _⟩ => balancedHist (1 + r0') (1 + m' + p') (2 + m' + q') r3' (1 + m') k')) :
    r0 = r0' ∧ m = m' ∧ p = p' ∧ r3 = r3' ∧ q = q' ∧ k = k' ∧ j = ⟨0, by omega⟩ := by
  match j with
  | ⟨0, _⟩ =>
    simp only [bal3Canon, balancedHist, Hist.mk.injEq] at heq
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  | ⟨1, _⟩ =>
    simp only [bal3Canon, balancedHist, Hist.mk.injEq] at heq; omega
  | ⟨2, _⟩ =>
    simp only [bal3Canon, balancedHist, Hist.mk.injEq] at heq; omega

/-- Exact balanced 3-cycle count `F3_bal(n)`: g.f. `x^10 / ((1 - x^9)(1 - x^6)(1 - x^2)^4)`. -/
def F3_bal (n : Nat) : Nat :=
  addWeight 9 (addWeight 6 (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10)))))) n

/-- Exact unbalanced 3-cycle count `F3_unbal(n)`: g.f. `x^8 / (1 - x^2)^3`. -/
def F3_unbal (n : Nat) : Nat :=
  addWeight 2 (addWeight 2 (addWeight 2 (delta 8))) n

/-- Combined 3-cycle count `F3(n) = F3_bal(n) + F3_unbal(n)` (OEIS A164735). -/
def F3 (n : Nat) : Nat := F3_bal n + F3_unbal n

def D3_apply (f : Nat → Int) : Nat → Int :=
  mulOneMinus 2 (mulOneMinus 2 (mulOneMinus 2 (mulOneMinus 2 (mulOneMinus 6 (mulOneMinus 9 f)))))

def N3 (n : Nat) : Int :=
  if n = 8 then 1 else if n = 14 then -1 else if n = 16 then 1
  else if n = 17 then -1 else if n = 19 then 1 else if n = 23 then 1
  else if n = 25 then -1 else 0

private theorem mulOneMinus_add_fun (w : Nat) (f g : Nat → Int) :
    mulOneMinus w (fun m => f m + g m) = fun m => mulOneMinus w f m + mulOneMinus w g m :=
  funext (mulOneMinus_add w f g)

/-- **Theorem K4c (Kauers–Koutschan Conjecture 23 Degree-23 Generating Function & Chai Wah Wu Order-23 Recurrence).** -/
theorem F3_kauers_koutschan_gf_identity (n : Nat) :
    D3_apply (fun m => (F3 m : Int)) n = N3 n := by
  have hsplit : D3_apply (fun m => (F3 m : Int)) n =
      D3_apply (fun m => (F3_bal m : Int)) n + D3_apply (fun m => (F3_unbal m : Int)) n := by
    have hfun : (fun m => (F3 m : Int)) = (fun m => (F3_bal m : Int) + (F3_unbal m : Int)) :=
      funext (fun m => by unfold F3; omega)
    rw [hfun]; unfold D3_apply
    rw [mulOneMinus_add_fun, mulOneMinus_add_fun, mulOneMinus_add_fun,
        mulOneMinus_add_fun, mulOneMinus_add_fun, mulOneMinus_add_fun]
  have hbal : D3_apply (fun m => (F3_bal m : Int)) n = (delta 10 n : Int) := by
    unfold D3_apply F3_bal
    have s1 : mulOneMinus 9 (fun m => (addWeight 9 (addWeight 6 (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10)))))) m : Int)) =
        fun m => (addWeight 6 (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10))))) m : Int) :=
      funext (mulOneMinus_addWeight 9 (by omega) _)
    rw [s1]
    have s2 : mulOneMinus 6 (fun m => (addWeight 6 (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10))))) m : Int)) =
        fun m => (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10)))) m : Int) :=
      funext (mulOneMinus_addWeight 6 (by omega) _)
    rw [s2]
    have s3 : mulOneMinus 2 (fun m => (addWeight 2 (addWeight 2 (addWeight 2 (addWeight 2 (delta 10)))) m : Int)) =
        fun m => (addWeight 2 (addWeight 2 (addWeight 2 (delta 10))) m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [s3]
    have s4 : mulOneMinus 2 (fun m => (addWeight 2 (addWeight 2 (addWeight 2 (delta 10))) m : Int)) =
        fun m => (addWeight 2 (addWeight 2 (delta 10)) m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [s4]
    have s5 : mulOneMinus 2 (fun m => (addWeight 2 (addWeight 2 (delta 10)) m : Int)) =
        fun m => (addWeight 2 (delta 10) m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [s5]
    exact mulOneMinus_addWeight 2 (by omega) (delta 10) n
  have hunbal : D3_apply (fun m => (F3_unbal m : Int)) n =
      mulOneMinus 2 (mulOneMinus 6 (mulOneMinus 9 (fun m => (delta 8 m : Int)))) n := by
    unfold D3_apply F3_unbal
    have c1 : ∀ g, mulOneMinus 2 (mulOneMinus 6 g) = mulOneMinus 6 (mulOneMinus 2 g) :=
      fun g => funext (mulOneMinus_comm 2 6 g)
    have c2 : ∀ g, mulOneMinus 2 (mulOneMinus 9 g) = mulOneMinus 9 (mulOneMinus 2 g) :=
      fun g => funext (mulOneMinus_comm 2 9 g)
    rw [c1, c2]
    have u1 : mulOneMinus 2 (fun m => (addWeight 2 (addWeight 2 (addWeight 2 (delta 8))) m : Int)) =
        fun m => (addWeight 2 (addWeight 2 (delta 8)) m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [u1, c1, c2]
    have u2 : mulOneMinus 2 (fun m => (addWeight 2 (addWeight 2 (delta 8)) m : Int)) =
        fun m => (addWeight 2 (delta 8) m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [u2, c1, c2]
    have u3 : mulOneMinus 2 (fun m => (addWeight 2 (delta 8) m : Int)) =
        fun m => (delta 8 m : Int) :=
      funext (mulOneMinus_addWeight 2 (by omega) _)
    rw [u3]
  rw [hsplit, hbal, hunbal]
  unfold mulOneMinus delta N3
  by_cases hn : n ≤ 26
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
           n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
           n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [show ¬(n = 10) by omega, show ¬(n = 8) by omega, show ¬(n = 14) by omega,
      show ¬(n = 16) by omega, show ¬(n = 17) by omega, show ¬(n = 19) by omega,
      show ¬(n = 23) by omega, show ¬(n = 25) by omega, show ¬(n < 2) by omega,
      show ¬(n < 6) by omega, show ¬(n < 9) by omega, show ¬(n - 2 < 6) by omega,
      show ¬(n - 2 < 9) by omega, show ¬(n - 6 < 9) by omega, show ¬(n - 2 - 6 < 9) by omega,
      show ¬(n - 2 = 8) by omega, show ¬(n - 6 = 8) by omega, show ¬(n - 9 = 8) by omega,
      show ¬(n - 2 - 6 = 8) by omega, show ¬(n - 2 - 9 = 8) by omega,
      show ¬(n - 6 - 9 = 8) by omega, show ¬(n - 2 - 6 - 9 = 8) by omega, ite_false]
    omega

theorem F3_chai_wah_wu_order23_recurrence (n : Nat) (hn : 26 ≤ n) :
    D3_apply (fun m => (F3 m : Int)) n = 0 := by
  rw [F3_kauers_koutschan_gf_identity n]
  unfold N3
  simp only [show ¬(n = 8) by omega, show ¬(n = 14) by omega, show ¬(n = 16) by omega,
    show ¬(n = 17) by omega, show ¬(n = 19) by omega, show ¬(n = 23) by omega,
    show ¬(n = 25) by omega, ite_false]

theorem F3_initial_values_match_A164735 :
    [F3 1, F3 2, F3 3, F3 4, F3 5, F3 6, F3 7, F3 8, F3 9, F3 10,
     F3 11, F3 12, F3 13, F3 14, F3 15, F3 16, F3 17, F3 18, F3 19, F3 20,
     F3 21, F3 22, F3 23, F3 24, F3 25] =
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 4,
     0, 10, 0, 20, 0, 36, 0, 60, 1, 94,
     4, 141, 10, 204, 21] := by
  decide

/-! ## Section 5: Infinite 7-Cycle Family (`6 + 2t`) & Both 5-Digit 4-Cycles -/

def fin7Next : Fin 7 → Fin 7
  | ⟨0, _⟩ => ⟨1, by omega⟩ | ⟨1, _⟩ => ⟨2, by omega⟩ | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩ | ⟨4, _⟩ => ⟨5, by omega⟩ | ⟨5, _⟩ => ⟨6, by omega⟩
  | ⟨6, _⟩ => ⟨0, by omega⟩

def sevenOrbit : Fin 7 → Hist
  | ⟨0, _⟩ => ⟨0, 0, 1, 0, 2, 1, 2, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨1, 0, 1, 0, 1, 0, 1, 1, 1, 0⟩
  | ⟨2, _⟩ => ⟨0, 1, 1, 0, 1, 1, 0, 1, 1, 0⟩
  | ⟨3, _⟩ => ⟨1, 0, 0, 1, 1, 1, 0, 1, 1, 0⟩
  | ⟨4, _⟩ => ⟨1, 0, 1, 0, 1, 1, 0, 0, 2, 0⟩
  | ⟨5, _⟩ => ⟨1, 0, 1, 1, 0, 0, 1, 0, 2, 0⟩
  | ⟨6, _⟩ => ⟨0, 0, 2, 1, 0, 0, 2, 0, 1, 0⟩

def sevenFam (t : Nat) : Hist := shiftE36 (sevenOrbit ⟨0, by omega⟩) t

theorem sevenBase_all_step_and_cert :
    ∀ j : Fin 7,
      kapStep (sevenOrbit j) = some (sevenOrbit (fin7Next j)) ∧
      renormCert7 (sevenOrbit j) = true ∧
      (sevenOrbit j).width = 6 := by
  decide

/-- **Theorem K5a (Exact Infinite 7-Cycle Family `6 + 2t`).** -/
theorem sevenFam_exact_period7 (t : Nat) :
    (sevenFam t).width = 6 + 2 * t ∧
    kapIter 7 (sevenFam t) = some (sevenFam t) ∧
    kapIter 1 (sevenFam t) ≠ some (sevenFam t) ∧
    kapIter 2 (sevenFam t) ≠ some (sevenFam t) ∧
    kapIter 3 (sevenFam t) ≠ some (sevenFam t) ∧
    kapIter 4 (sevenFam t) ≠ some (sevenFam t) ∧
    kapIter 5 (sevenFam t) ≠ some (sevenFam t) ∧
    kapIter 6 (sevenFam t) ≠ some (sevenFam t) := by
  have stepAt (j : Fin 7) :
      kapStep (shiftE36 (sevenOrbit j) t) = some (shiftE36 (sevenOrbit (fin7Next j)) t) :=
    kapStep_shift_e36 _ _ (sevenBase_all_step_and_cert j).1 (sevenBase_all_step_and_cert j).2.1 t
  have s0 : kapStep (shiftE36 (sevenOrbit ⟨0, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨1, by omega⟩) t) := stepAt ⟨0, by omega⟩
  have s1 : kapStep (shiftE36 (sevenOrbit ⟨1, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨2, by omega⟩) t) := stepAt ⟨1, by omega⟩
  have s2 : kapStep (shiftE36 (sevenOrbit ⟨2, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨3, by omega⟩) t) := stepAt ⟨2, by omega⟩
  have s3 : kapStep (shiftE36 (sevenOrbit ⟨3, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨4, by omega⟩) t) := stepAt ⟨3, by omega⟩
  have s4 : kapStep (shiftE36 (sevenOrbit ⟨4, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨5, by omega⟩) t) := stepAt ⟨4, by omega⟩
  have s5 : kapStep (shiftE36 (sevenOrbit ⟨5, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨6, by omega⟩) t) := stepAt ⟨5, by omega⟩
  have s6 : kapStep (shiftE36 (sevenOrbit ⟨6, by omega⟩) t) = some (shiftE36 (sevenOrbit ⟨0, by omega⟩) t) := stepAt ⟨6, by omega⟩
  have hne : ∀ j : Fin 7, j.val ≠ 0 → sevenOrbit j ≠ sevenOrbit ⟨0, by omega⟩ := by decide
  refine ⟨by unfold sevenFam; rw [shiftE36_width, (sevenBase_all_step_and_cert ⟨0, by omega⟩).2.2],
    by dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]; dsimp only; rw [s4]; dsimp only; rw [s5]; dsimp only; rw [s6],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sevenFam, kapIter]; rw [s0]; intro h; injection h with h'
    exact hne ⟨1, by omega⟩ (by decide) (shiftE36_inj h')
  · dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; intro h; injection h with h'
    exact hne ⟨2, by omega⟩ (by decide) (shiftE36_inj h')
  · dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; intro h; injection h with h'
    exact hne ⟨3, by omega⟩ (by decide) (shiftE36_inj h')
  · dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]; intro h; injection h with h'
    exact hne ⟨4, by omega⟩ (by decide) (shiftE36_inj h')
  · dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]; dsimp only; rw [s4]; intro h; injection h with h'
    exact hne ⟨5, by omega⟩ (by decide) (shiftE36_inj h')
  · dsimp only [sevenFam, kapIter]; rw [s0]; dsimp only; rw [s1]; dsimp only; rw [s2]; dsimp only; rw [s3]; dsimp only; rw [s4]; dsimp only; rw [s5]; intro h; injection h with h'
    exact hne ⟨6, by omega⟩ (by decide) (shiftE36_inj h')

/-- Explicit 5-digit 4-cycle histograms (`61974 -> 82962 -> 75933 -> 63954 -> 61974`
and `62964 -> 71973 -> 83952 -> 74943 -> 62964`), evaluated cleanly without deep `digits10` recursion. -/
def h4A0 : Hist := ⟨0, 1, 0, 0, 1, 0, 1, 1, 0, 1⟩
def h4A1 : Hist := ⟨0, 0, 2, 0, 0, 0, 1, 0, 1, 1⟩
def h4A2 : Hist := ⟨0, 0, 0, 2, 0, 1, 0, 1, 0, 1⟩
def h4A3 : Hist := ⟨0, 0, 0, 1, 1, 1, 1, 0, 0, 1⟩
def h4B0 : Hist := ⟨0, 0, 1, 0, 1, 0, 2, 0, 0, 1⟩
def h4B1 : Hist := ⟨0, 1, 0, 1, 0, 0, 0, 2, 0, 1⟩
def h4B2 : Hist := ⟨0, 0, 1, 1, 0, 1, 0, 0, 1, 1⟩
def h4B3 : Hist := ⟨0, 0, 0, 1, 2, 0, 0, 1, 0, 1⟩

/-- Both exact 5-digit 4-cycles (`61974` and `62964`) have exact minimal period 4 and disjoint orbits. -/
theorem fiveDigit_fourCycles_exact :
    histOf 61974 = h4A0 ∧ histOf 62964 = h4B0 ∧
    h4A0.width = 5 ∧ h4B0.width = 5 ∧
    kapIter 4 h4A0 = some h4A0 ∧ kapIter 1 h4A0 ≠ some h4A0 ∧ kapIter 2 h4A0 ≠ some h4A0 ∧ kapIter 3 h4A0 ≠ some h4A0 ∧
    kapIter 4 h4B0 = some h4B0 ∧ kapIter 1 h4B0 ≠ some h4B0 ∧ kapIter 2 h4B0 ≠ some h4B0 ∧ kapIter 3 h4B0 ≠ some h4B0 ∧
    h4A0 ≠ h4B0 ∧ kapIter 1 h4A0 ≠ some h4B0 ∧ kapIter 2 h4A0 ≠ some h4B0 ∧ kapIter 3 h4A0 ≠ some h4B0 := by
  have a0 : kapStep h4A0 = some h4A1 := by decide
  have a1 : kapStep h4A1 = some h4A2 := by decide
  have a2 : kapStep h4A2 = some h4A3 := by decide
  have a3 : kapStep h4A3 = some h4A0 := by decide
  have b0 : kapStep h4B0 = some h4B1 := by decide
  have b1 : kapStep h4B1 = some h4B2 := by decide
  have b2 : kapStep h4B2 = some h4B3 := by decide
  have b3 : kapStep h4B3 = some h4B0 := by decide
  refine ⟨by decide, by decide, rfl, rfl,
    by simp [kapIter, a0, a1, a2, a3], by simp [kapIter, a0]; decide,
    by simp [kapIter, a0, a1]; decide, by simp [kapIter, a0, a1, a2]; decide,
    by simp [kapIter, b0, b1, b2, b3], by simp [kapIter, b0]; decide,
    by simp [kapIter, b0, b1]; decide, by simp [kapIter, b0, b1, b2]; decide,
    by decide, by simp [kapIter, a0]; decide,
    by simp [kapIter, a0, a1]; decide, by simp [kapIter, a0, a1, a2]; decide⟩

end

end LtsFrontier.KaprekarCycles
