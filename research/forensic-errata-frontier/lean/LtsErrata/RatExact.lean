module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Exact Rational Arithmetic (`LtsErrata.RatExact`)

Zero-Mathlib, zero-`Classical.choice` exact rational numbers represented as pairs
`(num : Int, den : Nat)` with `den > 0`, equipped with exact equivalence (`eqQ`),
strict order (`ltQ`), and exact field operations. All proofs remain constructive
and depend on ZERO non-standard axioms (strictly within `[propext, Quot.sound]` or `[]`).
-/

@[expose] public section

namespace LtsErrata.RatExact

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq, Repr

def Q.ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def Q.mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def Q.add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def Q.sub (a b : Q) : Q :=
  Q.add a (Q.neg b)

def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact equivalence of rational fractions (`a.num * b.den = b.num * a.den`). -/
def Q.eqQ (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact strict order (`a.num * b.den < b.num * a.den`). -/
def Q.ltQ (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Exact non-strict order (`a.num * b.den ≤ b.num * a.den`). -/
def Q.leQ (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance : DecidableRel Q.eqQ := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance : DecidableRel Q.ltQ := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance : DecidableRel Q.leQ := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def Q.div (a b : Q) (hb : b.num ≠ 0) : Q :=
  if h : 0 < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.toNat,
      Nat.mul_pos a.den_pos (by omega)⟩
  else
    ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat,
      Nat.mul_pos a.den_pos (by omega)⟩

theorem Q.eqQ_refl (a : Q) : Q.eqQ a a := rfl

theorem Q.eqQ_symm {a b : Q} (h : Q.eqQ a b) : Q.eqQ b a := h.symm

theorem Q.eqQ_trans {a b c : Q} (hab : Q.eqQ a b) (hbc : Q.eqQ b c) : Q.eqQ a c := by
  unfold Q.eqQ at *
  have hbd : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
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
  exact Int.eq_of_mul_eq_mul_right hbd h1

end LtsErrata.RatExact
