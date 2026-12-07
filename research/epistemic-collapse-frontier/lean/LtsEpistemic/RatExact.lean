/-!
# Exact Constructive Rational Arithmetic (`RatQ`) — Zero-Mathlib, Zero-`Classical.choice`

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic

/-- Exact constructive rational `num / den` with positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def mkPos (n : Int) (d : Nat) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absQ (a : RatQ) : RatQ :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

/-- Cross-multiplied exact rational equality `a.num * b.den = b.num * a.den`. -/
def eqQ (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Cross-multiplied exact rational non-strict inequality `a ≤ b`. -/
def leQ (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Cross-multiplied exact rational strict inequality `a < b`. -/
def ltQ (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel eqQ := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel leQ := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel ltQ := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem den_int_ne_zero (a : RatQ) : (a.den : Int) ≠ 0 := by
  have := a.den_pos; omega

theorem eqQ_refl (a : RatQ) : eqQ a a := rfl

theorem eqQ_symm {a b : RatQ} (h : eqQ a b) : eqQ b a := h.symm

theorem eqQ_trans {a b c : RatQ} (hab : eqQ a b) (hbc : eqQ b c) : eqQ a c := by
  unfold eqQ at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem add_zero_left (a : RatQ) : eqQ (add zero a) a := by
  unfold eqQ add zero ofInt; simp

theorem add_zero_right (a : RatQ) : eqQ (add a zero) a := by
  unfold eqQ add zero ofInt; simp

theorem add_comm (a b : RatQ) : eqQ (add a b) (add b a) := by
  unfold eqQ add
  simp only [Int.natCast_mul]
  have h1 : a.num * ↑b.den + b.num * ↑a.den = b.num * ↑a.den + a.num * ↑b.den := Int.add_comm _ _
  have h2 : (↑b.den : Int) * ↑a.den = ↑a.den * ↑b.den := Int.mul_comm _ _
  rw [h1, h2]

theorem eqQ_add_congr {a1 a2 b1 b2 : RatQ} (ha : eqQ a1 a2) (hb : eqQ b1 b2) :
    eqQ (add a1 b1) (add a2 b2) := by
  unfold eqQ add at *
  simp only [Int.natCast_mul]
  calc (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
          rw [ha, hb]
    _ = (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem eqQ_mul_congr {a1 a2 b1 b2 : RatQ} (ha : eqQ a1 a2) (hb : eqQ b1 b2) :
    eqQ (mul a1 b1) (mul a2 b2) := by
  unfold eqQ mul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by ac_rfl

theorem eqQ_of_add_eq_left {a b c : RatQ} (h : eqQ (add c a) (add c b)) : eqQ a b := by
  unfold eqQ add at *
  simp only [Int.natCast_mul] at h
  have hc : (c.den : Int) ≠ 0 := den_int_ne_zero c
  have hc2 : (c.den : Int) * (c.den : Int) ≠ 0 := Int.mul_ne_zero hc hc
  have hdiff : (a.num * ↑b.den - b.num * ↑a.den) * (↑c.den * ↑c.den) = 0 := by
    have hexp1 : (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den) =
        c.num * ↑c.den * ↑a.den * ↑b.den + a.num * ↑b.den * (↑c.den * ↑c.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have hexp2 : (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den) =
        c.num * ↑c.den * ↑a.den * ↑b.den + b.num * ↑a.den * (↑c.den * ↑c.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hexp1, hexp2] at h
    have hEq := Int.add_left_cancel h
    rw [Int.sub_mul, hEq, Int.sub_self]
  have hz := (Int.mul_eq_zero.mp hdiff).resolve_right hc2
  omega

theorem eqQ_of_mul_eq_right {a b k : RatQ} (hk : k.num ≠ 0) (h : eqQ (mul a k) (mul b k)) :
    eqQ a b := by
  unfold eqQ mul at *
  simp only [Int.natCast_mul] at h
  have hkd : (k.den : Int) ≠ 0 := den_int_ne_zero k
  have hknd : k.num * (k.den : Int) ≠ 0 := Int.mul_ne_zero hk hkd
  have h1 : (a.num * ↑b.den) * (k.num * ↑k.den) = (b.num * ↑a.den) * (k.num * ↑k.den) := by
    calc (a.num * ↑b.den) * (k.num * ↑k.den)
        = a.num * k.num * (↑b.den * ↑k.den) := by ac_rfl
      _ = b.num * k.num * (↑a.den * ↑k.den) := h
      _ = (b.num * ↑a.den) * (k.num * ↑k.den) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hknd h1

theorem mul_zero_right (a : RatQ) : eqQ (mul a zero) zero := by
  unfold eqQ mul zero ofInt; simp

theorem mul_zero_left (a : RatQ) : eqQ (mul zero a) zero := by
  unfold eqQ mul zero ofInt; simp

theorem mul_one_right (a : RatQ) : eqQ (mul a one) a := by
  unfold eqQ mul one ofInt; simp

theorem mul_one_left (a : RatQ) : eqQ (mul one a) a := by
  unfold eqQ mul one ofInt; simp

theorem eqQ_of_add_eq_right {a b c : RatQ} (h : eqQ (add a c) (add b c)) : eqQ a b :=
  eqQ_of_add_eq_left (eqQ_trans (add_comm c a) (eqQ_trans h (add_comm b c)))

theorem num_eq_zero_of_eqQ_zero {a : RatQ} (h : eqQ a zero) : a.num = 0 := by
  unfold eqQ zero ofInt at h
  simp at h
  exact h

theorem eqQ_zero_of_num_eq_zero {a : RatQ} (h : a.num = 0) : eqQ a zero := by
  unfold eqQ zero ofInt
  simp [h]

theorem num_ne_zero_of_ltQ_zero {a : RatQ} (h : ltQ zero a) : a.num ≠ 0 := by
  unfold ltQ zero ofInt at h
  simp at h
  omega

theorem leQ_refl (a : RatQ) : leQ a a := Int.le_refl _

theorem leQ_trans {a b c : RatQ} (hab : leQ a b) (hbc : leQ b c) : leQ a c := by
  unfold leQ at *
  have ha : (0 : Int) < a.den := den_int_pos a
  have hb : (0 : Int) < b.den := den_int_pos b
  have hc : (0 : Int) < c.den := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.le_trans h1 (hmid ▸ h2)
  exact Int.le_of_mul_le_mul_right h3 hb

theorem ltQ_trans {a b c : RatQ} (hab : ltQ a b) (hbc : ltQ b c) : ltQ a c := by
  unfold ltQ at *
  have ha : (0 : Int) < a.den := den_int_pos a
  have hb : (0 : Int) < b.den := den_int_pos b
  have hc : (0 : Int) < c.den := den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_trans h1 (hmid ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem leQ_of_ltQ {a b : RatQ} (h : ltQ a b) : leQ a b := Int.le_of_lt h

theorem ltQ_irrefl (a : RatQ) : ¬ ltQ a a := Int.lt_irrefl _

theorem not_leQ_of_ltQ {a b : RatQ} (h : ltQ a b) : ¬ leQ b a := by
  unfold ltQ leQ at *; omega

theorem sumFin_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, eqQ (f i) (g i)) :
    eqQ ((List.finRange n).foldl (fun acc i => add acc (f i)) zero)
        ((List.finRange n).foldl (fun acc i => add acc (g i)) zero) := by
  suffices ∀ (xs : List (Fin n)) (a b : RatQ), eqQ a b →
      eqQ (xs.foldl (fun acc i => add acc (f i)) a)
          (xs.foldl (fun acc i => add acc (g i)) b) by
    exact this (List.finRange n) zero zero (eqQ_refl zero)
  intro xs
  induction xs with
  | nil => intro a b hab; exact hab
  | cons x xs ih =>
    intro a b hab
    exact ih (add a (f x)) (add b (g x)) (eqQ_add_congr hab (h x))

def sumList (xs : List RatQ) : RatQ :=
  xs.foldl add zero

theorem sumList_nil : sumList [] = zero := rfl

end RatQ

end LtsEpistemic
