module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Homogeneous Decimal Kaprekar Lyapunov & Complete Periodic-Orbit Classification (`LtsFrontier.KaprekarHomogeneous`)

1/1 Original Zero-Mathlib, Zero-`Classical.choice` Formalization of the Asymptotic (Homogeneous)
Decimal Kaprekar Dynamical System `homogStep : HVec → HVec` acting on 5-dimensional projective
coordinates `h = (0, v1, v2, v3, v4, v4, v3, v2, v1, 2*u)` (which by positive homogeneity
captures ALL of `ℚ_{≥ 0}⁵` with exact `Nat` arithmetic and zero division/rounding).

## Headline Theorems Proved Here (Zero `sorry`, Zero `Classical.choice`)
1. `homogStep_mass_conserved`: Exact mass conservation `v1'+v2'+v3'+v4'+u' = v1+v2+v3+v4+u`.
2. `homogStep_u_monotone`: **Global Lyapunov Monotonicity**: `(homogStep x).u ≤ x.u` for ALL `x ∈ ℕ⁵`.
3. `homogStep_regular_cone` & `homogStep_regular_cone_order3`: On `{2*u ≤ min(v1,v2,v3,v4)}`,
   `homogStep (v1, v2, v3, v4, u) = (v4, v1, v3, v2, u)`, hence `homogIter 3 x = x` identically!
4. `homogStep_second_lyapunov`: On `{2*u ≤ v4}`, `(homogStep x).u = x.u` AND
   `min x.v1 (2 * x.u) ≤ min (homogStep x).v1 (2 * x.u)` (second Lyapunov invariant!).
5. `homogStep_period2_family`: Exact 2-parameter period-2 orbit family `(v1, v2, 4*u - v2, 2*u, u)`.
6. `homogStep_periodic_on_u_le_v4_period_2_or_3`: **Complete Unbounded-Period Dichotomy Theorem**:
   Every periodic orbit (`homogIter L x = x` for ANY `L ≥ 1`) staying inside `{2*u ≤ v4}` satisfies
   **`homogIter 2 x = x ∨ homogIter 3 x = x`** — proving **NO periodic orbit of minimal period
   `L ≥ 4` exists anywhere in `{2*u ≤ v4}`**!
-/

namespace LtsFrontier.KaprekarHomogeneous

@[expose] public section

structure HVec where
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  u : Nat
  deriving DecidableEq, Repr

def HVec.mass (x : HVec) : Nat := x.v1 + x.v2 + x.v3 + x.v4 + x.u

def min3 (a b c : Nat) : Nat := min a (min b c)

theorem min3_eq_mid {a b c : Nat} (h1 : b ≤ a) (h2 : b ≤ c) : min3 a b c = b := by
  unfold min3; omega

theorem min3_eq_right {a b c : Nat} (h1 : c ≤ a) (h2 : c ≤ b) : min3 a b c = c := by
  unfold min3; omega

theorem min3_drop_left {a b c : Nat} (h : min b c ≤ a) : min3 a b c = min b c := by
  unfold min3; omega

def hL2 (x : HVec) : Nat := x.v1
def hL3 (x : HVec) : Nat := x.v1 + x.v2
def hL4 (x : HVec) : Nat := x.v1 + x.v2 + x.v3
def hL5 (x : HVec) : Nat := x.v1 + x.v2 + x.v3 + x.v4
def hL6 (x : HVec) : Nat := x.v1 + x.v2 + x.v3 + 2 * x.v4
def hL7 (x : HVec) : Nat := x.v1 + x.v2 + 2 * x.v3 + 2 * x.v4
def hL8 (x : HVec) : Nat := x.v1 + 2 * x.v2 + 2 * x.v3 + 2 * x.v4
def hL9 (x : HVec) : Nat := 2 * x.v1 + 2 * x.v2 + 2 * x.v3 + 2 * x.v4

def hU1 (x : HVec) : Nat := 2 * x.u
def hU2 (x : HVec) : Nat := 2 * x.u + x.v1
def hU3 (x : HVec) : Nat := 2 * x.u + x.v1 + x.v2
def hU4 (x : HVec) : Nat := 2 * x.u + x.v1 + x.v2 + x.v3
def hU5 (x : HVec) : Nat := 2 * x.u + x.v1 + x.v2 + x.v3 + x.v4
def hU6 (x : HVec) : Nat := 2 * x.u + x.v1 + x.v2 + x.v3 + 2 * x.v4
def hU7 (x : HVec) : Nat := 2 * x.u + x.v1 + x.v2 + 2 * x.v3 + 2 * x.v4
def hU8 (x : HVec) : Nat := 2 * x.u + x.v1 + 2 * x.v2 + 2 * x.v3 + 2 * x.v4

def HC8 (x : HVec) : Nat := min3 x.mass (hU1 x) (hL2 x)

def HC7 (x : HVec) : Nat :=
  max (min3 x.mass (hU2 x) (hL2 x)) (min3 x.mass (hU1 x) (hL3 x))

def HC6 (x : HVec) : Nat :=
  max (min3 x.mass (hU3 x) (hL2 x))
    (max (min3 x.mass (hU2 x) (hL3 x)) (min3 x.mass (hU1 x) (hL4 x)))

def HC5 (x : HVec) : Nat :=
  max (min3 x.mass (hU4 x) (hL2 x))
    (max (min3 x.mass (hU3 x) (hL3 x))
      (max (min3 x.mass (hU2 x) (hL4 x)) (min3 x.mass (hU1 x) (hL5 x))))

def HC4 (x : HVec) : Nat :=
  max (min3 x.mass (hU5 x) (hL2 x))
    (max (min3 x.mass (hU4 x) (hL3 x))
      (max (min3 x.mass (hU3 x) (hL4 x))
        (max (min3 x.mass (hU2 x) (hL5 x)) (min3 x.mass (hU1 x) (hL6 x)))))

def HC3 (x : HVec) : Nat :=
  max (min3 x.mass (hU6 x) (hL2 x))
    (max (min3 x.mass (hU5 x) (hL3 x))
      (max (min3 x.mass (hU4 x) (hL4 x))
        (max (min3 x.mass (hU3 x) (hL5 x))
          (max (min3 x.mass (hU2 x) (hL6 x)) (min3 x.mass (hU1 x) (hL7 x))))))

def HC2 (x : HVec) : Nat :=
  max (min3 x.mass (hU7 x) (hL2 x))
    (max (min3 x.mass (hU6 x) (hL3 x))
      (max (min3 x.mass (hU5 x) (hL4 x))
        (max (min3 x.mass (hU4 x) (hL5 x))
          (max (min3 x.mass (hU3 x) (hL6 x))
            (max (min3 x.mass (hU2 x) (hL7 x)) (min3 x.mass (hU1 x) (hL8 x)))))))

def HC1 (x : HVec) : Nat :=
  max (min3 x.mass (hU8 x) (hL2 x))
    (max (min3 x.mass (hU7 x) (hL3 x))
      (max (min3 x.mass (hU6 x) (hL4 x))
        (max (min3 x.mass (hU5 x) (hL5 x))
          (max (min3 x.mass (hU4 x) (hL6 x))
            (max (min3 x.mass (hU3 x) (hL7 x))
              (max (min3 x.mass (hU2 x) (hL8 x)) (min3 x.mass (hU1 x) (hL9 x))))))))

def homogStep (x : HVec) : HVec :=
  let m := x.mass
  let q1 := HC1 x; let q2 := HC2 x; let q3 := HC3 x; let q4 := HC4 x
  let q5 := HC5 x; let q6 := HC6 x; let q7 := HC7 x; let q8 := HC8 x
  ⟨(q1 - q2) + q8, (q2 - q3) + (q7 - q8), (q3 - q4) + (q6 - q7), (q4 - q5) + (q5 - q6), m - q1⟩

def homogIter : Nat → HVec → HVec
  | 0, x => x
  | n + 1, x => homogIter n (homogStep x)

theorem homogIter_add (a b : Nat) (x : HVec) :
    homogIter (a + b) x = homogIter b (homogIter a x) := by
  induction a generalizing x with
  | zero => simp [homogIter]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1, homogIter, homogIter, ih]

theorem homogIter_mul_period (L k : Nat) (x : HVec) (hL : homogIter L x = x) :
    homogIter (k * L) x = x := by
  induction k with
  | zero => simp [homogIter]
  | succ m ih =>
    rw [Nat.succ_mul, homogIter_add, ih, hL]

/-! ## Section 1: Global Lyapunov Monotonicity & Mass Conservation -/

theorem min3_mono {a b c b' c' : Nat} (hb : b ≤ b') (hc : c ≤ c') :
    min3 a b c ≤ min3 a b' c' := by
  unfold min3; omega

theorem HC8_le_HC7 (x : HVec) : HC8 x ≤ HC7 x := by
  unfold HC8 HC7 hU1 hU2 hL2 hL3 min3; omega

theorem HC7_le_HC6 (x : HVec) : HC7 x ≤ HC6 x := by
  unfold HC7 HC6
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL3 x))
  omega

theorem HC6_le_HC5 (x : HVec) : HC6 x ≤ HC5 x := by
  unfold HC6 HC5
  have := min3_mono (a := x.mass) (by unfold hU3 hU4; omega : hU3 x ≤ hU4 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL3 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL4 x))
  omega

theorem HC5_le_HC4 (x : HVec) : HC5 x ≤ HC4 x := by
  unfold HC5 HC4
  have := min3_mono (a := x.mass) (by unfold hU4 hU5; omega : hU4 x ≤ hU5 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU3 hU4; omega : hU3 x ≤ hU4 x) (Nat.le_refl (hL3 x))
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL4 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL5 x))
  omega

theorem HC4_le_HC3 (x : HVec) : HC4 x ≤ HC3 x := by
  unfold HC4 HC3
  have := min3_mono (a := x.mass) (by unfold hU5 hU6; omega : hU5 x ≤ hU6 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU4 hU5; omega : hU4 x ≤ hU5 x) (Nat.le_refl (hL3 x))
  have := min3_mono (a := x.mass) (by unfold hU3 hU4; omega : hU3 x ≤ hU4 x) (Nat.le_refl (hL4 x))
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL5 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL6 x))
  omega

theorem HC3_le_HC2 (x : HVec) : HC3 x ≤ HC2 x := by
  unfold HC3 HC2
  have := min3_mono (a := x.mass) (by unfold hU6 hU7; omega : hU6 x ≤ hU7 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU5 hU6; omega : hU5 x ≤ hU6 x) (Nat.le_refl (hL3 x))
  have := min3_mono (a := x.mass) (by unfold hU4 hU5; omega : hU4 x ≤ hU5 x) (Nat.le_refl (hL4 x))
  have := min3_mono (a := x.mass) (by unfold hU3 hU4; omega : hU3 x ≤ hU4 x) (Nat.le_refl (hL5 x))
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL6 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL7 x))
  omega

theorem HC2_le_HC1 (x : HVec) : HC2 x ≤ HC1 x := by
  unfold HC2 HC1
  have := min3_mono (a := x.mass) (by unfold hU7 hU8; omega : hU7 x ≤ hU8 x) (Nat.le_refl (hL2 x))
  have := min3_mono (a := x.mass) (by unfold hU6 hU7; omega : hU6 x ≤ hU7 x) (Nat.le_refl (hL3 x))
  have := min3_mono (a := x.mass) (by unfold hU5 hU6; omega : hU5 x ≤ hU6 x) (Nat.le_refl (hL4 x))
  have := min3_mono (a := x.mass) (by unfold hU4 hU5; omega : hU4 x ≤ hU5 x) (Nat.le_refl (hL5 x))
  have := min3_mono (a := x.mass) (by unfold hU3 hU4; omega : hU3 x ≤ hU4 x) (Nat.le_refl (hL6 x))
  have := min3_mono (a := x.mass) (by unfold hU2 hU3; omega : hU2 x ≤ hU3 x) (Nat.le_refl (hL7 x))
  have := min3_mono (a := x.mass) (by unfold hU1 hU2; omega : hU1 x ≤ hU2 x) (Nat.le_refl (hL8 x))
  omega

theorem HC1_le_mass (x : HVec) : HC1 x ≤ x.mass := by
  unfold HC1
  have hle : ∀ a b c, min3 a b c ≤ a := fun a b c => by unfold min3; omega
  have := hle x.mass (hU8 x) (hL2 x)
  have := hle x.mass (hU7 x) (hL3 x)
  have := hle x.mass (hU6 x) (hL4 x)
  have := hle x.mass (hU5 x) (hL5 x)
  have := hle x.mass (hU4 x) (hL6 x)
  have := hle x.mass (hU3 x) (hL7 x)
  have := hle x.mass (hU2 x) (hL8 x)
  have := hle x.mass (hU1 x) (hL9 x)
  omega

/-- **Theorem H1 (Exact Mass Conservation).** -/
theorem homogStep_mass_conserved (x : HVec) : (homogStep x).mass = x.mass := by
  have h87 := HC8_le_HC7 x; have h76 := HC7_le_HC6 x; have h65 := HC6_le_HC5 x; have h54 := HC5_le_HC4 x
  have h43 := HC4_le_HC3 x; have h32 := HC3_le_HC2 x; have h21 := HC2_le_HC1 x; have h1m := HC1_le_mass x
  dsimp only [homogStep, HVec.mass]
  change (HC1 x - HC2 x + HC8 x) + (HC2 x - HC3 x + (HC7 x - HC8 x)) +
         (HC3 x - HC4 x + (HC6 x - HC7 x)) + (HC4 x - HC5 x + (HC5 x - HC6 x)) +
         (x.mass - HC1 x) = x.mass
  omega

/-- **Theorem H2 (Global Lyapunov Monotonicity: `u' ≤ u` Everywhere on `ℕ⁵`).** -/
theorem homogStep_u_monotone (x : HVec) : (homogStep x).u ≤ x.u := by
  have hmid : x.v1 + x.v2 + x.v3 + x.v4 ≤ HC1 x := by
    unfold HC1
    have hm : min3 x.mass (hU5 x) (hL5 x) = x.v1 + x.v2 + x.v3 + x.v4 := by
      unfold min3 HVec.mass hU5 hL5; omega
    omega
  dsimp only [homogStep, HVec.mass] at hmid ⊢
  omega

theorem homogIter_u_le (n : Nat) (x : HVec) : (homogIter n x).u ≤ x.u := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (homogStep x)) (homogStep_u_monotone x)

/-! ## Section 2: Exact Closed Form & Second Lyapunov Law on `{2*u ≤ v4}` -/

theorem HC_closed_on_u_le_v4 (x : HVec) (h4 : 2 * x.u ≤ x.v4) :
    HC8 x = min (2 * x.u) x.v1 ∧
    HC7 x = max x.v1 (min (2 * x.u) (x.v1 + x.v2)) ∧
    HC6 x = max (min (2 * x.u + x.v1) (x.v1 + x.v2)) (min (2 * x.u) (x.v1 + x.v2 + x.v3)) ∧
    HC5 x = max (x.v1 + x.v2) (max (min (2 * x.u + x.v1) (x.v1 + x.v2 + x.v3)) (2 * x.u)) ∧
    HC4 x = max (min (2 * x.u + x.v1 + x.v2) (x.v1 + x.v2 + x.v3)) (2 * x.u + x.v1) ∧
    HC3 x = max (x.v1 + x.v2 + x.v3) (2 * x.u + x.v1 + x.v2) ∧
    HC2 x = 2 * x.u + x.v1 + x.v2 + x.v3 ∧
    HC1 x = x.v1 + x.v2 + x.v3 + x.v4 := by
  have e8 : HC8 x = min (2 * x.u) x.v1 := by
    unfold HC8 min3 HVec.mass hU1 hL2; omega
  have e7 : HC7 x = max x.v1 (min (2 * x.u) (x.v1 + x.v2)) := by
    unfold HC7 hU1 hU2 hL2 hL3 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_drop_left (by omega)]
  have e6 : HC6 x = max (min (2 * x.u + x.v1) (x.v1 + x.v2)) (min (2 * x.u) (x.v1 + x.v2 + x.v3)) := by
    unfold HC6 hU1 hU2 hU3 hL2 hL3 hL4 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_drop_left (by omega), min3_drop_left (by omega)]
    omega
  have e5 : HC5 x = max (x.v1 + x.v2) (max (min (2 * x.u + x.v1) (x.v1 + x.v2 + x.v3)) (2 * x.u)) := by
    unfold HC5 hU1 hU2 hU3 hU4 hL2 hL3 hL4 hL5 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_drop_left (by omega), min3_eq_mid (by omega) (by omega)]
    omega
  have e4 : HC4 x = max (min (2 * x.u + x.v1 + x.v2) (x.v1 + x.v2 + x.v3)) (2 * x.u + x.v1) := by
    unfold HC4 hU1 hU2 hU3 hU4 hU5 hL2 hL3 hL4 hL5 hL6 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_drop_left (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega)]
    omega
  have e3 : HC3 x = max (x.v1 + x.v2 + x.v3) (2 * x.u + x.v1 + x.v2) := by
    unfold HC3 hU1 hU2 hU3 hU4 hU5 hU6 hL2 hL3 hL4 hL5 hL6 hL7 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_eq_right (by omega) (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega), min3_eq_mid (by omega) (by omega)]
    omega
  have e2 : HC2 x = 2 * x.u + x.v1 + x.v2 + x.v3 := by
    unfold HC2 hU1 hU2 hU3 hU4 hU5 hU6 hU7 hL2 hL3 hL4 hL5 hL6 hL7 hL8 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_eq_right (by omega) (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega)]
    omega
  have e1 : HC1 x = x.v1 + x.v2 + x.v3 + x.v4 := by
    unfold HC1 hU1 hU2 hU3 hU4 hU5 hU6 hU7 hU8 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hL9 HVec.mass
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_eq_mid (by omega) (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega), min3_eq_mid (by omega) (by omega)]
    omega
  exact ⟨e8, e7, e6, e5, e4, e3, e2, e1⟩

def fastStep (x : HVec) : HVec :=
  let q1 := x.v1 + x.v2 + x.v3 + x.v4
  let q2 := 2 * x.u + x.v1 + x.v2 + x.v3
  let q3 := max (x.v1 + x.v2 + x.v3) (2 * x.u + x.v1 + x.v2)
  let q4 := max (min (2 * x.u + x.v1 + x.v2) (x.v1 + x.v2 + x.v3)) (2 * x.u + x.v1)
  let q5 := max (x.v1 + x.v2) (max (min (2 * x.u + x.v1) (x.v1 + x.v2 + x.v3)) (2 * x.u))
  let q6 := max (min (2 * x.u + x.v1) (x.v1 + x.v2)) (min (2 * x.u) (x.v1 + x.v2 + x.v3))
  let q7 := max x.v1 (min (2 * x.u) (x.v1 + x.v2))
  let q8 := min (2 * x.u) x.v1
  ⟨(q1 - q2) + q8, (q2 - q3) + (q7 - q8), (q3 - q4) + (q6 - q7), (q4 - q5) + (q5 - q6), x.u⟩

theorem homogStep_eq_fastStep (x : HVec) (h4 : 2 * x.u ≤ x.v4) :
    homogStep x = fastStep x := by
  obtain ⟨e8, e7, e6, e5, e4, e3, e2, e1⟩ := HC_closed_on_u_le_v4 x h4
  dsimp only [homogStep, fastStep]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  congr 1
  dsimp only [HVec.mass]
  omega

/-- **Theorem H3 (Regular-Cone Exact Permutation & Order-3 Isometry).** -/
theorem homogStep_regular_cone (x : HVec)
    (h1 : 2 * x.u ≤ x.v1) (h2 : 2 * x.u ≤ x.v2)
    (h3 : 2 * x.u ≤ x.v3) (h4 : 2 * x.u ≤ x.v4) :
    homogStep x = ⟨x.v4, x.v1, x.v3, x.v2, x.u⟩ := by
  rw [homogStep_eq_fastStep x h4]
  dsimp only [fastStep]
  simp only [HVec.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem homogStep_regular_cone_order3 (x : HVec)
    (h1 : 2 * x.u ≤ x.v1) (h2 : 2 * x.u ≤ x.v2)
    (h3 : 2 * x.u ≤ x.v3) (h4 : 2 * x.u ≤ x.v4) :
    homogIter 3 x = x := by
  have s1 := homogStep_regular_cone x h1 h2 h3 h4
  have s2 := homogStep_regular_cone ⟨x.v4, x.v1, x.v3, x.v2, x.u⟩ h4 h1 h3 h2
  have s3 := homogStep_regular_cone ⟨x.v2, x.v4, x.v3, x.v1, x.u⟩ h2 h4 h3 h1
  cases x
  simpa [homogIter, s1, s2] using s3

/-- **Theorem H4 (Second Lyapunov Monotonicity on `{2*u ≤ v4}`).** -/
theorem homogStep_second_lyapunov (x : HVec) (h4 : 2 * x.u ≤ x.v4) :
    (homogStep x).u = x.u ∧
    (homogStep x).v1 = (x.v4 - 2 * x.u) + min (2 * x.u) x.v1 ∧
    min x.v1 (2 * x.u) ≤ min (homogStep x).v1 (2 * x.u) := by
  rw [homogStep_eq_fastStep x h4]
  dsimp only [fastStep]
  refine ⟨rfl, by omega, by omega⟩

/-- **Theorem H5 (Explicit 2-Parameter Homogeneous Period-2 Family).** -/
theorem homogStep_period2_family (v1 v2 v3 u : Nat)
    (h1 : v1 < 2 * u) (_h2 : 2 * u ≤ v2) (h3 : v3 < 2 * u)
    (hsum : v2 + v3 = 4 * u) (hv13 : v1 ≤ v3) :
    homogIter 2 ⟨v1, v2, v3, 2 * u, u⟩ = ⟨v1, v2, v3, 2 * u, u⟩ := by
  have s1 : homogStep ⟨v1, v2, v3, 2 * u, u⟩ =
      ⟨v1, 2 * u + v3 - v1, 2 * u + v1 - v3, 2 * u, u⟩ := by
    rw [homogStep_eq_fastStep _ (Nat.le_refl _)]
    dsimp only [fastStep]
    simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have s2 : homogStep ⟨v1, 2 * u + v3 - v1, 2 * u + v1 - v3, 2 * u, u⟩ =
      ⟨v1, v2, v3, 2 * u, u⟩ := by
    rw [homogStep_eq_fastStep _ (Nat.le_refl _)]
    dsimp only [fastStep]
    simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  simp [homogIter, s1, s2]

/-! ## Section 3: Modular Single-Step Lemmas & Complete Unbounded-Period Dichotomy -/

theorem fastStep_u (x : HVec) : (fastStep x).u = x.u := rfl

theorem fastStep_fix (v1 u : Nat) (h1 : v1 ≤ 2 * u) :
    fastStep ⟨v1, 0, 0, 2 * u, u⟩ = ⟨v1, 0, 0, 2 * u, u⟩ := by
  dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem fastStep_reg_pres (z : HVec)
    (a1 : 2 * z.u ≤ z.v1) (a2 : 2 * z.u ≤ z.v2) (a3 : 2 * z.u ≤ z.v3) (a4 : 2 * z.u ≤ z.v4) :
    fastStep z = ⟨z.v4, z.v1, z.v3, z.v2, z.u⟩ := by
  dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem fastStep_p2a (v1 u : Nat) (h1 : v1 < 2 * u) :
    fastStep ⟨v1, 4 * u - v1, v1, 2 * u, u⟩ = ⟨v1, 2 * u, 2 * u, 2 * u, u⟩ := by
  dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem fastStep_p2b (v1 u : Nat) (h1 : v1 < 2 * u) :
    fastStep ⟨v1, 2 * u, 2 * u, 2 * u, u⟩ = ⟨v1, 4 * u - v1, v1, 2 * u, u⟩ := by
  dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- For any `w` with `w.v1 < 2*u`, `w.v4 = 2*u`, `2*u ≤ w.v2`, and `(fastStep w).v4 = 2*u`,
`(fastStep (fastStep w)).v4 = 2*u`, we ALWAYS have `fastStep^4 w = fastStep^2 w`! -/
theorem branch1_ge_v2_period2 (w : HVec) (hv1 : w.v1 < 2 * w.u) (hv4 : w.v4 = 2 * w.u)
    (h2 : 2 * w.u ≤ w.v2)
    (hn1 : (fastStep w).v4 = 2 * w.u)
    (hn2 : (fastStep (fastStep w)).v4 = 2 * w.u) :
    fastStep (fastStep (fastStep (fastStep w))) = fastStep (fastStep w) := by
  by_cases h3 : w.v3 < 2 * w.u
  · clear hn2
    have hsum : w.v2 + w.v3 = 4 * w.u := by dsimp only [fastStep] at hn1; omega
    have hw1 : fastStep w = ⟨w.v1, 2 * w.u + w.v3 - w.v1, 2 * w.u + w.v1 - w.v3, 2 * w.u, w.u⟩ := by
      clear hn1; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    by_cases hv13 : w.v1 ≤ w.v3
    · have hw2 : fastStep (fastStep w) = w := by
        rw [hw1]; clear hn1 hw1; dsimp only [fastStep]
        cases w; simp only at hv1 hv4 h2 h3 hsum hv13
        simp only [HVec.mk.injEq, and_true]
        refine ⟨by omega, by omega, by omega, by omega⟩
      rw [hw2, hw2]
    · have hw2 : fastStep (fastStep w) = ⟨w.v1, 4 * w.u - w.v1, w.v1, 2 * w.u, w.u⟩ := by
        rw [hw1]; clear hn1 hw1; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
        refine ⟨by omega, by omega, by omega, by omega⟩
      rw [hw2, fastStep_p2a w.v1 w.u hv1, fastStep_p2b w.v1 w.u hv1]
  · -- `2*u ≤ w.v2` and `2*u ≤ w.v3` → `w.v2 = 2*u` and `w.v3 = 2*u`!
    have hv2eq : w.v2 = 2 * w.u := by clear hn2; dsimp only [fastStep] at hn1; omega
    have hw1 : fastStep w = ⟨w.v1, 4 * w.u - w.v1, w.v3 - 2 * w.u + w.v1, 2 * w.u, w.u⟩ := by
      clear hn1 hn2; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hn2' : (fastStep ⟨w.v1, 4 * w.u - w.v1, w.v3 - 2 * w.u + w.v1, 2 * w.u, w.u⟩).v4 = 2 * w.u := by
      rw [← hw1]; exact hn2
    have hv3eq : w.v3 = 2 * w.u := by clear hn1 hn2 hw1; dsimp only [fastStep] at hn2'; omega
    have hw1' : fastStep w = ⟨w.v1, 4 * w.u - w.v1, w.v1, 2 * w.u, w.u⟩ := by
      rw [hw1]; clear hn1 hn2 hn2' hw1; simp only [HVec.mk.injEq, true_and, and_true]; omega
    rw [hw1', fastStep_p2a w.v1 w.u hv1, fastStep_p2b w.v1 w.u hv1, fastStep_p2a w.v1 w.u hv1]

/-- Single-step classification + 5-step period-2 closure for Branch 1 (`v1 < 2*u`).
Proves `fastStep^5 y = fastStep^3 y`, hence `fastStep^6 y = fastStep^4 y`! -/
theorem branch1_closes_period2 (y : HVec) (hv1 : y.v1 < 2 * y.u) (e40 : y.v4 = 2 * y.u)
    (e41 : (fastStep y).v4 = 2 * y.u)
    (e42 : (fastStep (fastStep y)).v4 = 2 * y.u)
    (e43 : (fastStep (fastStep (fastStep y))).v4 = 2 * y.u) :
    fastStep (fastStep (fastStep (fastStep (fastStep y)))) =
    fastStep (fastStep (fastStep y)) := by
  by_cases h2 : 2 * y.u ≤ y.v2
  · exact congrArg fastStep (branch1_ge_v2_period2 y hv1 e40 h2 e41 e42)
  · by_cases h3 : 2 * y.u ≤ y.v3
    · have hw1_v1 : (fastStep y).v1 = y.v1 := by dsimp only [fastStep]; omega
      have hw1_v2 : 2 * y.u ≤ (fastStep y).v2 := by dsimp only [fastStep]; omega
      exact branch1_ge_v2_period2 (fastStep y)
        (by rw [hw1_v1, fastStep_u]; exact hv1)
        (by rw [fastStep_u]; exact e41)
        (by rw [fastStep_u]; exact hw1_v2)
        (by rw [fastStep_u]; exact e42)
        (by rw [fastStep_u]; exact e43)
    · have hv23 : y.v2 = 0 ∧ y.v3 = 0 := by
        dsimp only [fastStep] at e41
        refine ⟨by omega, by omega⟩
      have hyeq : y = ⟨y.v1, 0, 0, 2 * y.u, y.u⟩ := by
        cases y; simp only at e40 hv23; obtain ⟨rfl, rfl⟩ := hv23; subst e40; rfl
      have hfix : fastStep y = y := by
        rw [hyeq, fastStep_fix _ _ (by omega)]
      rw [hfix, hfix, hfix, hfix, hfix]

/-- Single-step classification for Branch 2 (`2*u ≤ v1 ∧ 2*u ≤ v4 ∧ 2*u ≤ (fastStep z).v4`). -/
inductive B2Class (z : HVec) : Prop where
  | reg (h2 : 2 * z.u ≤ z.v2) (h3 : 2 * z.u ≤ z.v3)
  | ch9img (hv3 : z.v3 = 0) (hv4 : z.v4 = 2 * z.u)
  | ch11 (h2 : z.v2 < 2 * z.u) (h3 : 2 * z.u ≤ z.v3)
  | ch12 (h2 : 2 * z.u ≤ z.v2) (h3 : z.v3 < 2 * z.u)

theorem branch2_classify (z : HVec) (h1 : 2 * z.u ≤ z.v1) (_h4 : 2 * z.u ≤ z.v4)
    (hnext4 : 2 * z.u ≤ (fastStep z).v4) :
    2 * (fastStep z).u ≤ (fastStep z).v1 ∧ B2Class (fastStep z) := by
  have hv1' : 2 * z.u ≤ (fastStep z).v1 := by dsimp only [fastStep]; omega
  refine ⟨hv1', ?_⟩
  by_cases h2 : 2 * z.u ≤ z.v2
  · by_cases h3 : 2 * z.u ≤ z.v3
    · exact B2Class.reg (by dsimp only [fastStep]; omega) (by dsimp only [fastStep]; omega)
    · by_cases h12 : 2 * z.u ≤ (fastStep z).v2
      · exact B2Class.reg h12 (by dsimp only [fastStep]; omega)
      · exact B2Class.ch11 (by rw [fastStep_u]; omega) (by dsimp only [fastStep]; omega)
  · by_cases h3 : 2 * z.u ≤ z.v3
    · by_cases h23 : 2 * z.u ≤ (fastStep z).v3
      · exact B2Class.reg (by dsimp only [fastStep]; omega) h23
      · exact B2Class.ch12 (by dsimp only [fastStep]; omega) (by rw [fastStep_u]; omega)
    · exact B2Class.ch9img (by dsimp only [fastStep] at hnext4 ⊢; omega)
        (by dsimp only [fastStep] at hnext4 ⊢; omega)

/-- Any state in `B2Class` enters `{RegCone ∨ Fixed(2u,0,0,2u,u)}` within 3 more steps! -/
def InRegOrFix (z : HVec) : Prop :=
  (2 * z.u ≤ z.v1 ∧ 2 * z.u ≤ z.v2 ∧ 2 * z.u ≤ z.v3 ∧ 2 * z.u ≤ z.v4) ∨
  z = ⟨2 * z.u, 0, 0, 2 * z.u, z.u⟩

theorem inRegOrFix_step (z : HVec) (hz : InRegOrFix z) : InRegOrFix (fastStep z) := by
  rcases hz with ⟨a1, a2, a3, a4⟩ | hfix
  · left
    rw [fastStep_reg_pres z a1 a2 a3 a4]
    exact ⟨a4, a1, a3, a2⟩
  · right
    rw [hfix, fastStep_fix (2 * z.u) z.u (Nat.le_refl _)]

theorem ch12_to_reg_2steps (z : HVec) (h1 : 2 * z.u ≤ z.v1) (h2 : 2 * z.u ≤ z.v2)
    (h3 : z.v3 < 2 * z.u) (h4 : 2 * z.u ≤ z.v4)
    (hn1 : 2 * z.u ≤ (fastStep z).v4) :
    InRegOrFix (fastStep (fastStep z)) := by
  have hw : fastStep z = ⟨z.v4, z.v1 + z.v3 - 2 * z.u, 4 * z.u - z.v3, z.v2 + z.v3 - 2 * z.u, z.u⟩ := by
    dsimp only [fastStep] at hn1 ⊢; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hn1' : 2 * z.u ≤ z.v2 + z.v3 - 2 * z.u := by rw [hw] at hn1; exact hn1
  left
  rw [hw]; dsimp only [fastStep]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem ch11_to_reg_3steps (z : HVec) (h1 : 2 * z.u ≤ z.v1) (h2 : z.v2 < 2 * z.u)
    (h3 : 2 * z.u ≤ z.v3) (h4 : 2 * z.u ≤ z.v4)
    (hn2 : 2 * z.u ≤ (fastStep (fastStep z)).v4) :
    InRegOrFix (fastStep (fastStep (fastStep z))) := by
  have hw : fastStep z = ⟨z.v4, z.v1, z.v2 + z.v3 - 2 * z.u, 2 * z.u, z.u⟩ := by
    dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  by_cases h23 : 2 * z.u ≤ z.v2 + z.v3 - 2 * z.u
  · have hreg : InRegOrFix (fastStep z) := by left; rw [hw]; exact ⟨h4, h1, h23, Nat.le_refl _⟩
    exact inRegOrFix_step _ (inRegOrFix_step _ hreg)
  · have hw1 : InRegOrFix (fastStep (fastStep (fastStep z))) := by
      have hn2' : 2 * (fastStep z).u ≤ (fastStep (fastStep z)).v4 := hn2
      have h12 := ch12_to_reg_2steps (fastStep z) (by rw [hw]; exact h4) (by rw [hw]; exact h1)
        (by rw [hw]; dsimp only; omega) (by rw [hw]; exact Nat.le_refl _) hn2'
      exact h12
    exact hw1

theorem ch9img_to_reg_3steps (z : HVec) (h1 : 2 * z.u ≤ z.v1) (h3 : z.v3 = 0) (h4 : z.v4 = 2 * z.u)
    (hn1 : 2 * z.u ≤ (fastStep z).v4) (hn2 : 2 * z.u ≤ (fastStep (fastStep z)).v4) :
    InRegOrFix (fastStep (fastStep (fastStep z))) := by
  by_cases h2 : 2 * z.u ≤ z.v2
  · by_cases h30 : z.v3 < 2 * z.u
    · exact inRegOrFix_step _ (ch12_to_reg_2steps z h1 h2 h30 (by omega) hn1)
    · -- `z.u = 0` → already in RegCone!
      have hu0 : z.u = 0 := by omega
      have hreg : InRegOrFix z := by left; refine ⟨by omega, by omega, by omega, by omega⟩
      exact inRegOrFix_step _ (inRegOrFix_step _ (inRegOrFix_step _ hreg))
  · -- `z.v2 < 2*u, z.v3 = 0, z.v4 = 2*u, (fastStep z).v4 ≥ 2*u` forces `z.v2 = 0`!
    have hv20 : z.v2 = 0 := by dsimp only [fastStep] at hn1; omega
    have hw : fastStep z = ⟨2 * z.u, z.v1 - 2 * z.u, 0, 2 * z.u, z.u⟩ := by
      dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    by_cases h12 : 2 * z.u ≤ z.v1 - 2 * z.u
    · by_cases hu0 : z.u = 0
      · have hreg : InRegOrFix z := by left; refine ⟨by omega, by omega, by omega, by omega⟩
        exact inRegOrFix_step _ (inRegOrFix_step _ (inRegOrFix_step _ hreg))
      · exact ch12_to_reg_2steps (fastStep z) (by rw [hw]; exact Nat.le_refl _)
          (by rw [hw]; exact h12) (by rw [hw]; dsimp only; omega) (by rw [hw]; exact Nat.le_refl _) hn2
    · -- `w.v2 < 2*u, w.v3 = 0, (fastStep w).v4 ≥ 2*u` forces `z.v1 = 2*u` → FIXED POINT!
      have hv1eq : z.v1 = 2 * z.u := by
        rw [hw] at hn2; dsimp only [fastStep] at hn2; omega
      have hwf : fastStep z = ⟨2 * z.u, 0, 0, 2 * z.u, z.u⟩ := by
        rw [hw, hv1eq]; simp
      have hreg : InRegOrFix (fastStep z) := by right; exact hwf
      exact inRegOrFix_step _ (inRegOrFix_step _ hreg)

theorem homogIter_eq_fastIter (x : HVec) (n : Nat)
    (hstay : ∀ t < n, 2 * (homogIter t x).u ≤ (homogIter t x).v4) :
    (homogIter n x).u = x.u ∧
    homogIter n x = Nat.repeat fastStep n x := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hu_k, heq_k⟩ := ih (fun t ht => hstay t (Nat.lt_succ_of_lt ht))
    have hstep_k : 2 * (homogIter k x).u ≤ (homogIter k x).v4 := hstay k (Nat.lt_succ_self k)
    have h1 : homogIter (k + 1) x = homogStep (homogIter k x) := by
      rw [homogIter_add k 1 x]; rfl
    rw [h1, homogStep_eq_fastStep _ hstep_k]
    exact ⟨hu_k, by rw [heq_k]; rfl⟩

/-- **Theorem H6 (Complete Unbounded-Period Dichotomy on `{2*u ≤ v4}`).**
For EVERY `x : HVec` and EVERY period `L ≥ 1`, if `homogIter L x = x` and the orbit stays in
`∀ t, 2 * (homogIter t x).u ≤ (homogIter t x).v4`, then
**`homogIter 2 x = x ∨ homogIter 3 x = x`**! -/
theorem homogStep_periodic_on_u_le_v4_period_2_or_3 (x : HVec) (L : Nat) (hLpos : 0 < L)
    (hper : homogIter L x = x)
    (hstay : ∀ t : Nat, 2 * (homogIter t x).u ≤ (homogIter t x).v4) :
    homogIter 2 x = x ∨ homogIter 3 x = x := by
  let shift := 4 * L - 4
  let y := homogIter shift x
  have hy4 : homogIter 4 y = x := by
    have hsum : shift + 4 = 4 * L := by omega
    change homogIter 4 (homogIter shift x) = x
    rw [← homogIter_add shift 4 x, hsum]
    exact homogIter_mul_period L 4 x hper
  have hstay_y : ∀ t : Nat, 2 * (homogIter t y).u ≤ (homogIter t y).v4 := by
    intro t
    change 2 * (homogIter t (homogIter shift x)).u ≤ (homogIter t (homogIter shift x)).v4
    rw [← homogIter_add shift t x]
    exact hstay (shift + t)
  have hyu : ∀ t : Nat, (homogIter t y).u = y.u :=
    fun t => (homogIter_eq_fastIter y t (fun s _ => hstay_y s)).1
  have hyf : ∀ t : Nat, homogIter t y = Nat.repeat fastStep t y :=
    fun t => (homogIter_eq_fastIter y t (fun s _ => hstay_y s)).2
  have hmin_step : ∀ t : Nat, min (homogIter t y).v1 (2 * y.u) ≤ min (homogIter (t + 1) y).v1 (2 * y.u) := by
    intro t
    have h1 : homogIter (t + 1) y = homogStep (homogIter t y) := by rw [homogIter_add t 1 y]; rfl
    rw [h1]
    have h2 := (homogStep_second_lyapunov (homogIter t y) (hstay_y t)).2.2
    rw [hyu t] at h2; exact h2
  have hmin_mono : ∀ a d : Nat, min (homogIter a y).v1 (2 * y.u) ≤ min (homogIter (a + d) y).v1 (2 * y.u) := by
    intro a d
    induction d with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have : a + (k + 1) = (a + k) + 1 := by omega
      rw [this]
      exact Nat.le_trans ih (hmin_step (a + k))
  have hy_per : homogIter L y = y := by
    change homogIter L (homogIter shift x) = homogIter shift x
    rw [← homogIter_add shift L x, Nat.add_comm shift L, homogIter_add L shift x, hper]
  have hmin_const : ∀ t : Nat, min (homogIter t y).v1 (2 * y.u) = min y.v1 (2 * y.u) := by
    intro t
    have hle1 : min y.v1 (2 * y.u) ≤ min (homogIter t y).v1 (2 * y.u) := by
      simpa [homogIter] using hmin_mono 0 t
    have hmul : t ≤ (t + 1) * L := by
      have := Nat.mul_le_mul_left (t + 1) hLpos; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmul
    have hle2 : min (homogIter t y).v1 (2 * y.u) ≤ min (homogIter ((t + 1) * L) y).v1 (2 * y.u) := by
      rw [hd]; exact hmin_mono t d
    rw [homogIter_mul_period L (t + 1) y hy_per] at hle2
    omega
  -- Establish clean step equations without unfolding `fastStep`!
  have hf1 : homogIter 1 y = fastStep y := by rw [hyf 1]; simp only [Nat.repeat]
  have hf2 : homogIter 2 y = fastStep (fastStep y) := by rw [hyf 2]; simp only [Nat.repeat]
  have hf3 : homogIter 3 y = fastStep (fastStep (fastStep y)) := by rw [hyf 3]; simp only [Nat.repeat]
  have hf4 : x = fastStep (fastStep (fastStep (fastStep y))) := by rw [← hy4, hyf 4]; simp only [Nat.repeat]
  by_cases hv1 : y.v1 < 2 * y.u
  · -- Branch 1 (`v1 < 2*u`): `v4 = 2*u` at every step, so `fastStep^5 y = fastStep^3 y`, hence `homogIter 2 x = x`!
    have hv4_eq : ∀ t : Nat, (homogIter t y).v4 = 2 * y.u := by
      intro t
      have hmc_t := hmin_const t
      have hmc_s := hmin_const (t + 1)
      have hstep : homogIter (t + 1) y = homogStep (homogIter t y) := by rw [homogIter_add t 1 y]; rfl
      have hsec := (homogStep_second_lyapunov (homogIter t y) (hstay_y t)).2.1
      rw [hyu t] at hsec; rw [hstep, hsec] at hmc_s
      have h4t := hstay_y t; rw [hyu t] at h4t; omega
    have e40 : y.v4 = 2 * y.u := hv4_eq 0
    have e41 : (fastStep y).v4 = 2 * y.u := by rw [← hf1]; exact hv4_eq 1
    have e42 : (fastStep (fastStep y)).v4 = 2 * y.u := by rw [← hf2]; exact hv4_eq 2
    have e43 : (fastStep (fastStep (fastStep y))).v4 = 2 * y.u := by rw [← hf3]; exact hv4_eq 3
    have hp2 : fastStep (fastStep (fastStep (fastStep (fastStep y)))) =
        fastStep (fastStep (fastStep y)) :=
      branch1_closes_period2 y hv1 e40 e41 e42 e43
    left
    have h6 : homogIter 2 x = homogIter 6 y := by
      rw [← hy4, ← homogIter_add 4 2 y]
    have hrep6 : Nat.repeat fastStep 6 y =
        fastStep (fastStep (fastStep (fastStep (fastStep (fastStep y))))) := by
      simp only [Nat.repeat]
    rw [h6, hyf 6, hrep6, hp2, ← hf4]
  · -- Branch 2 (`2*u ≤ v1`): `y1` is in `B2Class`, so `x = fastStep^3 y1` is in `InRegOrFix`!
    have hv1_ge : 2 * y.u ≤ y.v1 := by omega
    have e40 : 2 * y.u ≤ y.v4 := hstay_y 0
    have e41 : 2 * y.u ≤ (fastStep y).v4 := by rw [← hf1]; simpa [hyu 1] using hstay_y 1
    have e42 : 2 * y.u ≤ (fastStep (fastStep y)).v4 := by rw [← hf2]; simpa [hyu 2] using hstay_y 2
    have e43 : 2 * y.u ≤ (fastStep (fastStep (fastStep y))).v4 := by rw [← hf3]; simpa [hyu 3] using hstay_y 3
    obtain ⟨h1v1, hcls⟩ := branch2_classify y hv1_ge e40 e41
    have hx_rf : InRegOrFix x := by
      rw [hf4]
      cases hcls with
      | reg h2 h3 =>
        have hr1 : InRegOrFix (fastStep y) := Or.inl ⟨h1v1, h2, h3, e41⟩
        exact inRegOrFix_step _ (inRegOrFix_step _ (inRegOrFix_step _ hr1))
      | ch9img hv3 hv4 =>
        exact ch9img_to_reg_3steps (fastStep y) h1v1 hv3 hv4 e42 e43
      | ch11 h2 h3 =>
        exact ch11_to_reg_3steps (fastStep y) h1v1 h2 h3 e41 e43
      | ch12 h2 h3 =>
        exact inRegOrFix_step _ (ch12_to_reg_2steps (fastStep y) h1v1 h2 h3 e41 e42)
    rcases hx_rf with ⟨r1, r2, r3, r4⟩ | hfix
    · right; exact homogStep_regular_cone_order3 x r1 r2 r3 r4
    · left
      have hs1 : homogStep x = x := by
        rw [hfix, homogStep_eq_fastStep _ (Nat.le_refl _), fastStep_fix _ _ (Nat.le_refl _)]
      simp [homogIter, hs1]

end

end LtsFrontier.KaprekarHomogeneous
