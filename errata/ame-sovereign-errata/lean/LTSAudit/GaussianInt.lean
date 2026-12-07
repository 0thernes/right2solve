module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Exact Constructive Arithmetic (`GInt`, `RatQ`, `GRat`)

Zero-Mathlib, zero-`Classical.choice` exact arithmetic types used across the
sovereign Lean 4.35.0 verification core.
-/

@[expose] public section

namespace LTSAudit

/-- Constructive non-negativity of squares in `ℤ` (zero-Mathlib). -/
theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ Int.ofNat n * Int.ofNat n
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hneg : Int.negSucc n ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg

/-- Exact Gaussian integer `re + im * i`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def I : GInt := ⟨0, 1⟩
def ofInt (n : Int) : GInt := ⟨n, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

instance : Zero GInt := ⟨zero⟩
instance : One GInt := ⟨one⟩
instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

theorem normSq_nonneg (a : GInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 : 0 ≤ a.re * a.re := int_mul_self_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_mul_self_nonneg a.im
  omega

theorem normSq_eq_zero_iff (a : GInt) : a.normSq = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have h1 : 0 ≤ a.re * a.re := int_mul_self_nonneg a.re
    have h2 : 0 ≤ a.im * a.im := int_mul_self_nonneg a.im
    have hre0 : a.re * a.re = 0 := by omega
    have him0 : a.im * a.im = 0 := by omega
    have hre : a.re = 0 := by
      cases Int.mul_eq_zero.mp hre0 with
      | inl h0 => exact h0
      | inr h0 => exact h0
    have him : a.im = 0 := by
      cases Int.mul_eq_zero.mp him0 with
      | inl h0 => exact h0
      | inr h0 => exact h0
    cases a
    simp only at hre him
    subst hre; subst him; rfl
  · intro h
    subst h
    rfl

end GInt

/-- Exact unreduced rational fraction `num / den` with positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : RatQ := ⟨Int.ofNat n, 1, by omega⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def Eqv (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def Lt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def Le (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

instance : DecidableRel Eqv := fun _a _b => inferInstanceAs (Decidable (_ = _))
instance : DecidableRel Lt := fun _a _b => inferInstanceAs (Decidable (_ < _))
instance : DecidableRel Le := fun _a _b => inferInstanceAs (Decidable (_ ≤ _))

def norm (q : RatQ) : RatQ :=
  let g := Nat.gcd q.num.natAbs q.den
  if hg : 0 < g then
    ⟨q.num / Int.ofNat g, q.den / g, Nat.div_pos (Nat.le_of_dvd q.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else q

def add (a b : RatQ) : RatQ :=
  norm ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  norm ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RatQ) : RatQ :=
  if _h : a.num > 0 then
    ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if _h2 : a.num < 0 then
    ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ofInt 0

def div (a b : RatQ) : RatQ := mul a (inv b)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Sub RatQ := ⟨sub⟩
instance : Neg RatQ := ⟨neg⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩

theorem eqv_refl (a : RatQ) : Eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : Eqv a b) (hbc : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  have hbpos : Int.ofNat b.den ≠ 0 := by
    intro h0
    have hd : b.den = 0 := Int.ofNat.inj h0
    have := b.den_pos
    omega
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den =
      c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by rw [Int.mul_right_comm]
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [hab]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by rw [Int.mul_right_comm]
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [hbc]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hbpos hmul

theorem norm_eqv (q : RatQ) : Eqv (norm q) q := by
  unfold norm
  dsimp only
  by_cases hg : 0 < Nat.gcd q.num.natAbs q.den
  · simp only [hg, ↓reduceDIte]
    unfold Eqv
    dsimp only
    have hd1 : Int.ofNat (Nat.gcd q.num.natAbs q.den) ∣ q.num :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _
    have hmul1 : q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) *
        Int.ofNat (Nat.gcd q.num.natAbs q.den) = q.num := Int.ediv_mul_cancel hd1
    have hmul2 : q.den / Nat.gcd q.num.natAbs q.den *
        Nat.gcd q.num.natAbs q.den = q.den := Nat.div_mul_cancel hd2
    have hmul2i : Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) *
        Int.ofNat (Nat.gcd q.num.natAbs q.den) = Int.ofNat q.den := by
      have hcast : Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den * Nat.gcd q.num.natAbs q.den) =
          Int.ofNat q.den := congrArg Int.ofNat hmul2
      simpa [Int.ofNat_eq_natCast] using hcast
    have hg0 : Int.ofNat (Nat.gcd q.num.natAbs q.den) ≠ 0 := by
      intro h0
      have : Nat.gcd q.num.natAbs q.den = 0 := Int.ofNat.inj h0
      omega
    apply Int.eq_of_mul_eq_mul_right hg0
    calc q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) * Int.ofNat q.den *
          Int.ofNat (Nat.gcd q.num.natAbs q.den)
        = (q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den) *
            Int.ofNat (Nat.gcd q.num.natAbs q.den)) * Int.ofNat q.den := by
          rw [Int.mul_right_comm]
      _ = q.num * Int.ofNat q.den := by rw [hmul1]
      _ = q.num * (Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) *
            Int.ofNat (Nat.gcd q.num.natAbs q.den)) := by rw [hmul2i]
      _ = q.num * Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) *
            Int.ofNat (Nat.gcd q.num.natAbs q.den) := by rw [Int.mul_assoc]
  · simp only [hg, ↓reduceDIte]
    exact eqv_refl q

end RatQ

structure GRat where
  re : RatQ
  im : RatQ
  deriving Repr

namespace GRat

def zero : GRat := ⟨0, 0⟩
def one : GRat := ⟨1, 0⟩
def ofRat (r : RatQ) : GRat := ⟨r, 0⟩
def add (a b : GRat) : GRat := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GRat) : GRat := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GRat) : GRat := ⟨-a.re, -a.im⟩
def mul (a b : GRat) : GRat := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GRat) : GRat := ⟨a.re, -a.im⟩
def normSq (a : GRat) : RatQ := a.re * a.re + a.im * a.im

instance : Zero GRat := ⟨zero⟩
instance : One GRat := ⟨one⟩
instance : Add GRat := ⟨add⟩
instance : Sub GRat := ⟨sub⟩
instance : Neg GRat := ⟨neg⟩
instance : Mul GRat := ⟨mul⟩

end GRat

end LTSAudit
