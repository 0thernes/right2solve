module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import KaprekarGlobal.ConeDichotomy

/-!
# Unconditional Global 5D Homogeneous Kaprekar Period Dichotomy (`KaprekarGlobal.GlobalDichotomy`)

Completely resolves Open Problem 4.2 of Donahue (2026) in zero-Mathlib, zero-`Classical.choice`
Lean 4.35.0, removing the cone hypothesis `{2*u ≤ v4}` altogether.

## Headline Theorems (Zero `sorry`, Zero `Classical.choice`, Axioms ⊆ `[propext, Quot.sound]`)
1. `homogStep_u_eq_faces`: Exact 5-face characterization of the zero-`u`-loss locus
   `Z = {x ∈ ℕ⁵ : (homogStep x).u = x.u}`.
2. `homogStep_second_lyapunov_global`: Global Second Lyapunov Law over all of `Z`:
   `(homogStep x).u = x.u → min x.v1 (2 * x.u) ≤ min (homogStep x).v1 (2 * x.u)`.
3. `periodic_exit_C_exact`: Every periodic exit point `y ∈ C` (`2*u ≤ y.v4, u > 0`) whose image
   leaves `C` is strictly one of two 1-parameter states:
   `y = ⟨0, 2*u, 0, 2*u, u⟩` (period 2) or `y = ⟨2*u, 2*u, 0, 2*u, u⟩` (period 3).
4. `homogStep_global_unconditional_period_dichotomy`: **Theorem G1 (Global Period Dichotomy)** —
   for EVERY `x ∈ ℕ⁵` and EVERY `L > 0`, `homogIter L x = x → homogIter 2 x = x ∨ homogIter 3 x = x`.
   No cone hypothesis required anywhere; periods `≥ 4` are impossible throughout all of `ℕ⁵`.
5. `homogStep_exterior_periodic_classification`: **Theorem G2 (Complete Exterior Classification)** —
   a point `x ∈ ℕ⁵` with `2 * x.u > x.v4` is periodic iff it lies in one of exactly six explicit
   families (four fixed-point families plus the two unique 1-parameter cone-crossing bridges).
6. `homogStep_strict_exterior_orbit_fixed`: **Theorem G3** — every periodic orbit remaining
   strictly outside `C = {2*u ≤ v4}` is a fixed point (`homogStep x = x`).
-/

namespace KaprekarGlobal.GlobalDichotomy

open KaprekarGlobal.ConeDichotomy

@[expose] public section

/-! ## Section 1: Exact 5-Face Characterization of the Zero-`u`-Loss Locus `Z` -/

theorem homogStep_u_eq_iff_HC1 (x : HVec) :
    (homogStep x).u = x.u ↔ HC1 x = x.v1 + x.v2 + x.v3 + x.v4 := by
  have hmid : x.v1 + x.v2 + x.v3 + x.v4 ≤ HC1 x := by
    unfold HC1
    have hm : min3 x.mass (hU5 x) (hL5 x) = x.v1 + x.v2 + x.v3 + x.v4 := by
      unfold min3 HVec.mass hU5 hL5; omega
    omega
  have hle := HC1_le_mass x
  dsimp only [homogStep, HVec.mass] at hle ⊢
  omega

/-- **Theorem Z1 (Exact 5-Face Decomposition of `Z = {x : (homogStep x).u = x.u}`).** -/
theorem homogStep_u_eq_faces (x : HVec) (hu : (homogStep x).u = x.u) :
    (2 * x.u ≤ x.v4) ∨
    (x.v4 = 0 ∧ 2 * x.u ≤ x.v3) ∨
    (x.v4 = 0 ∧ x.v3 = 0 ∧ 2 * x.u ≤ x.v2) ∨
    (x.v4 = 0 ∧ x.v3 = 0 ∧ x.v2 = 0 ∧ 2 * x.u ≤ x.v1) ∨
    (x.v4 = 0 ∧ x.v3 = 0 ∧ x.v2 = 0 ∧ x.v1 = 0) := by
  have h1 : HC1 x = x.v1 + x.v2 + x.v3 + x.v4 := (homogStep_u_eq_iff_HC1 x).mp hu
  have ht4 : min3 x.mass (hU4 x) (hL6 x) ≤ x.v1 + x.v2 + x.v3 + x.v4 := by
    rw [← h1]; unfold HC1; omega
  have ht3 : min3 x.mass (hU3 x) (hL7 x) ≤ x.v1 + x.v2 + x.v3 + x.v4 := by
    rw [← h1]; unfold HC1; omega
  have ht2 : min3 x.mass (hU2 x) (hL8 x) ≤ x.v1 + x.v2 + x.v3 + x.v4 := by
    rw [← h1]; unfold HC1; omega
  have ht1 : min3 x.mass (hU1 x) (hL9 x) ≤ x.v1 + x.v2 + x.v3 + x.v4 := by
    rw [← h1]; unfold HC1; omega
  unfold min3 HVec.mass hU4 hL6 at ht4
  unfold min3 HVec.mass hU3 hL7 at ht3
  unfold min3 HVec.mass hU2 hL8 at ht2
  unfold min3 HVec.mass hU1 hL9 at ht1
  by_cases c4 : 2 * x.u ≤ x.v4
  · exact Or.inl c4
  · have hv4 : x.v4 = 0 := by omega
    by_cases c3 : 2 * x.u ≤ x.v3
    · exact Or.inr (Or.inl ⟨hv4, c3⟩)
    · have hv3 : x.v3 = 0 := by omega
      by_cases c2 : 2 * x.u ≤ x.v2
      · exact Or.inr (Or.inr (Or.inl ⟨hv4, hv3, c2⟩))
      · have hv2 : x.v2 = 0 := by omega
        by_cases c1 : 2 * x.u ≤ x.v1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv4, hv3, hv2, c1⟩)))
        · have hv1 : x.v1 = 0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv4, hv3, hv2, hv1⟩)))

/-- If `0 < x.v4 < 2 * x.u`, then `homogStep x` strictly drops `u`. -/
theorem homogStep_u_lt_of_mid_v4 (x : HVec) (hpos : 0 < x.v4) (hlt : x.v4 < 2 * x.u) :
    (homogStep x).u < x.u := by
  have hle := homogStep_u_monotone x
  by_cases heq : (homogStep x).u = x.u
  · exfalso
    rcases homogStep_u_eq_faces x heq with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · omega

/-- If `x.v4 = 0` and `0 < x.v3 < 2 * x.u`, then `homogStep x` strictly drops `u`. -/
theorem homogStep_u_lt_of_mid_v3 (x : HVec) (hv4 : x.v4 = 0)
    (hpos : 0 < x.v3) (hlt : x.v3 < 2 * x.u) : (homogStep x).u < x.u := by
  have hle := homogStep_u_monotone x
  by_cases heq : (homogStep x).u = x.u
  · exfalso
    rcases homogStep_u_eq_faces x heq with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  · omega

/-- If `x.v4 = 0`, `x.v3 = 0`, and `0 < x.v2 < 2 * x.u`, then `homogStep x` strictly drops `u`. -/
theorem homogStep_u_lt_of_mid_v2 (x : HVec) (hv4 : x.v4 = 0) (hv3 : x.v3 = 0)
    (hpos : 0 < x.v2) (hlt : x.v2 < 2 * x.u) : (homogStep x).u < x.u := by
  have hle := homogStep_u_monotone x
  by_cases heq : (homogStep x).u = x.u
  · exfalso
    rcases homogStep_u_eq_faces x heq with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
  · omega

/-! ## Section 2: Exact Closed-Form Step Equations on All Four Exterior Faces -/

theorem min3_le_mid {a b c k : Nat} (h : b ≤ k) : min3 a b c ≤ k := by
  unfold min3; omega

theorem min3_le_right {a b c k : Nat} (h : c ≤ k) : min3 a b c ≤ k := by
  unfold min3; omega

theorem min3_eq_zero_right (a b : Nat) : min3 a b 0 = 0 := by
  unfold min3; omega

theorem homogStep_face5 (u : Nat) :
    homogStep ⟨0, 0, 0, 0, u⟩ = ⟨0, 0, 0, 0, u⟩ := by
  let x : HVec := ⟨0, 0, 0, 0, u⟩
  have e8 : HC8 x = 0 := by simp [HC8, hL2, x, min3_eq_zero_right]
  have e7 : HC7 x = 0 := by simp [HC7, hL2, hL3, x, min3_eq_zero_right]
  have e6 : HC6 x = 0 := by simp [HC6, hL2, hL3, hL4, x, min3_eq_zero_right]
  have e5 : HC5 x = 0 := by simp [HC5, hL2, hL3, hL4, hL5, x, min3_eq_zero_right]
  have e4 : HC4 x = 0 := by simp [HC4, hL2, hL3, hL4, hL5, hL6, x, min3_eq_zero_right]
  have e3 : HC3 x = 0 := by simp [HC3, hL2, hL3, hL4, hL5, hL6, hL7, x, min3_eq_zero_right]
  have e2 : HC2 x = 0 := by simp [HC2, hL2, hL3, hL4, hL5, hL6, hL7, hL8, x, min3_eq_zero_right]
  have e1 : HC1 x = 0 := by simp [HC1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, x, min3_eq_zero_right]
  unfold homogStep
  dsimp only
  change (⟨(HC1 x - HC2 x) + HC8 x, (HC2 x - HC3 x) + (HC7 x - HC8 x),
    (HC3 x - HC4 x) + (HC6 x - HC7 x), (HC4 x - HC5 x) + (HC5 x - HC6 x), x.mass - HC1 x⟩ : HVec) =
    ⟨0, 0, 0, 0, u⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp [x, HVec.mass]

theorem homogStep_face4 (v1 u : Nat) (h1 : 2 * u ≤ v1) :
    homogStep ⟨v1, 0, 0, 0, u⟩ = ⟨2 * u, v1 - 2 * u, 0, 0, u⟩ := by
  let x : HVec := ⟨v1, 0, 0, 0, u⟩
  have e8 : HC8 x = 2 * u := by unfold HC8 min3 HVec.mass hU1 hL2; dsimp [x]; omega
  have e7 : HC7 x = v1 := by unfold HC7 min3 HVec.mass hU1 hU2 hL2 hL3; dsimp [x]; omega
  have e6 : HC6 x = v1 := by unfold HC6 min3 HVec.mass hU1 hU2 hU3 hL2 hL3 hL4; dsimp [x]; omega
  have e5 : HC5 x = v1 := by unfold HC5 min3 HVec.mass hU1 hU2 hU3 hU4 hL2 hL3 hL4 hL5; dsimp [x]; omega
  have e4 : HC4 x = v1 := by
    unfold HC4 min3 HVec.mass hU1 hU2 hU3 hU4 hU5 hL2 hL3 hL4 hL5 hL6; dsimp [x]; omega
  have e3 : HC3 x = v1 := by
    unfold HC3 min3 HVec.mass hU1 hU2 hU3 hU4 hU5 hU6 hL2 hL3 hL4 hL5 hL6 hL7; dsimp [x]; omega
  have e2 : HC2 x = v1 := by
    unfold HC2 min3 HVec.mass hU1 hU2 hU3 hU4 hU5 hU6 hU7 hL2 hL3 hL4 hL5 hL6 hL7 hL8; dsimp [x]; omega
  have e1 : HC1 x = v1 := by
    unfold HC1 min3 HVec.mass hU1 hU2 hU3 hU4 hU5 hU6 hU7 hU8 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hL9
    dsimp [x]; omega
  change homogStep x = ⟨2 * u, v1 - 2 * u, 0, 0, u⟩
  dsimp only [homogStep]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  dsimp only [x, HVec.mass]
  simp only [HVec.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem homogStep_face3 (v1 v2 u : Nat) (h2 : 2 * u ≤ v2) :
    homogStep ⟨v1, v2, 0, 0, u⟩ =
      ⟨min v1 (2 * u), max v1 (2 * u) - min v1 (2 * u), min v1 (2 * u), v2 - 2 * u, u⟩ := by
  let x : HVec := ⟨v1, v2, 0, 0, u⟩
  have e8 : HC8 x = min (2 * u) v1 := by
    unfold HC8 min3 HVec.mass hU1 hL2; dsimp [x]; omega
  have e7 : HC7 x = max v1 (2 * u) := by
    unfold HC7 min3 HVec.mass hU1 hU2 hL2 hL3; dsimp [x]; omega
  have e6 : HC6 x = 2 * u + v1 := by
    unfold HC6 min3 HVec.mass hU1 hU2 hU3 hL2 hL3 hL4; dsimp [x]; omega
  have e5 : HC5 x = v1 + v2 := by
    unfold HC5 min3 HVec.mass hU1 hU2 hU3 hU4 hL2 hL3 hL4 hL5; dsimp [x]; omega
  have e4 : HC4 x = v1 + v2 := by
    unfold HC4 min3 HVec.mass hU1 hU2 hU3 hU4 hU5 hL2 hL3 hL4 hL5 hL6; dsimp [x]; omega
  have e3 : HC3 x = v1 + v2 := by
    unfold HC3
    have hge : v1 + v2 ≤ min3 x.mass (hU5 x) (hL3 x) := by
      unfold min3 HVec.mass hU5 hL3; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL2 x) (k := v1 + v2) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL3 x) (k := v1 + v2) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL4 x) (k := v1 + v2) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU3 x) (c := hL5 x) (k := v1 + v2) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU2 x) (c := hL6 x) (k := v1 + v2) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_right (a := x.mass) (b := hU1 x) (c := hL7 x) (k := v1 + v2) (by unfold hL7; dsimp only [x]; omega)
    omega
  have e2 : HC2 x = v1 + v2 := by
    unfold HC2
    have hge : v1 + v2 ≤ min3 x.mass (hU6 x) (hL3 x) := by
      unfold min3 HVec.mass hU6 hL3; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU7 x) (c := hL2 x) (k := v1 + v2) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL3 x) (k := v1 + v2) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL4 x) (k := v1 + v2) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL5 x) (k := v1 + v2) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU3 x) (c := hL6 x) (k := v1 + v2) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_right (a := x.mass) (b := hU2 x) (c := hL7 x) (k := v1 + v2) (by unfold hL7; dsimp only [x]; omega)
    have b7 := min3_le_mid   (a := x.mass) (b := hU1 x) (c := hL8 x) (k := v1 + v2) (by unfold hU1; dsimp only [x]; omega)
    omega
  have e1 : HC1 x = v1 + v2 := by
    unfold HC1
    have hge : v1 + v2 ≤ min3 x.mass (hU5 x) (hL5 x) := by
      unfold min3 HVec.mass hU5 hL5; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU8 x) (c := hL2 x) (k := v1 + v2) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU7 x) (c := hL3 x) (k := v1 + v2) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL4 x) (k := v1 + v2) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL5 x) (k := v1 + v2) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL6 x) (k := v1 + v2) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_right (a := x.mass) (b := hU3 x) (c := hL7 x) (k := v1 + v2) (by unfold hL7; dsimp only [x]; omega)
    have b7 := min3_le_mid   (a := x.mass) (b := hU2 x) (c := hL8 x) (k := v1 + v2) (by unfold hU2; dsimp only [x]; omega)
    have b8 := min3_le_mid   (a := x.mass) (b := hU1 x) (c := hL9 x) (k := v1 + v2) (by unfold hU1; dsimp only [x]; omega)
    omega
  change homogStep x = _
  dsimp only [homogStep]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  dsimp only [x, HVec.mass]
  simp only [HVec.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

def face2Step (v1 v2 v3 u : Nat) : HVec :=
  let q1 := v1 + v2 + v3
  let q4 := max (min (2 * u + v1 + v2) (v1 + v2 + v3)) (2 * u + v1)
  let q5 := max (v1 + v2) (min (2 * u + v1) (v1 + v2 + v3))
  let q6 := max (min (2 * u + v1) (v1 + v2)) (min (2 * u) (v1 + v2 + v3))
  let q7 := max v1 (min (2 * u) (v1 + v2))
  let q8 := min (2 * u) v1
  ⟨q8, q7 - q8, (q1 - q4) + (q6 - q7), (q4 - q5) + (q5 - q6), u⟩

theorem homogStep_face2 (v1 v2 v3 u : Nat) (h3 : 2 * u ≤ v3) :
    homogStep ⟨v1, v2, v3, 0, u⟩ = face2Step v1 v2 v3 u := by
  let x : HVec := ⟨v1, v2, v3, 0, u⟩
  have e8 : HC8 x = min (2 * u) v1 := by
    unfold HC8 min3 HVec.mass hU1 hL2; dsimp [x]; omega
  have e7 : HC7 x = max v1 (min (2 * u) (v1 + v2)) := by
    unfold HC7 hU1 hU2 hL2 hL3 HVec.mass; dsimp [x]
    rw [min3_eq_right (by omega) (by omega), min3_drop_left (by omega)]
  have e6 : HC6 x = max (min (2 * u + v1) (v1 + v2)) (min (2 * u) (v1 + v2 + v3)) := by
    unfold HC6 hU1 hU2 hU3 hL2 hL3 hL4 HVec.mass; dsimp [x]
    rw [min3_eq_right (by omega) (by omega), min3_drop_left (by omega), min3_drop_left (by omega)]
    omega
  have e5 : HC5 x = max (v1 + v2) (min (2 * u + v1) (v1 + v2 + v3)) := by
    unfold HC5 hU1 hU2 hU3 hU4 hL2 hL3 hL4 hL5 HVec.mass; dsimp [x]
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_drop_left (by omega), min3_eq_mid (by omega) (by omega)]
    omega
  have e4 : HC4 x = max (min (2 * u + v1 + v2) (v1 + v2 + v3)) (2 * u + v1) := by
    unfold HC4 hU1 hU2 hU3 hU4 hU5 hL2 hL3 hL4 hL5 hL6 HVec.mass; dsimp [x]
    rw [min3_eq_right (by omega) (by omega), min3_eq_right (by omega) (by omega),
        min3_drop_left (by omega), min3_eq_mid (by omega) (by omega),
        min3_eq_mid (by omega) (by omega)]
    omega
  have e3 : HC3 x = v1 + v2 + v3 := by
    unfold HC3
    have hge : v1 + v2 + v3 ≤ min3 x.mass (hU4 x) (hL4 x) := by
      unfold min3 HVec.mass hU4 hL4; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL2 x) (k := v1 + v2 + v3) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL3 x) (k := v1 + v2 + v3) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL4 x) (k := v1 + v2 + v3) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU3 x) (c := hL5 x) (k := v1 + v2 + v3) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU2 x) (c := hL6 x) (k := v1 + v2 + v3) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_mid   (a := x.mass) (b := hU1 x) (c := hL7 x) (k := v1 + v2 + v3) (by unfold hU1; dsimp only [x]; omega)
    omega
  have e2 : HC2 x = v1 + v2 + v3 := by
    unfold HC2
    have hge : v1 + v2 + v3 ≤ min3 x.mass (hU5 x) (hL4 x) := by
      unfold min3 HVec.mass hU5 hL4; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU7 x) (c := hL2 x) (k := v1 + v2 + v3) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL3 x) (k := v1 + v2 + v3) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL4 x) (k := v1 + v2 + v3) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL5 x) (k := v1 + v2 + v3) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU3 x) (c := hL6 x) (k := v1 + v2 + v3) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_mid   (a := x.mass) (b := hU2 x) (c := hL7 x) (k := v1 + v2 + v3) (by unfold hU2; dsimp only [x]; omega)
    have b7 := min3_le_mid   (a := x.mass) (b := hU1 x) (c := hL8 x) (k := v1 + v2 + v3) (by unfold hU1; dsimp only [x]; omega)
    omega
  have e1 : HC1 x = v1 + v2 + v3 := by
    unfold HC1
    have hge : v1 + v2 + v3 ≤ min3 x.mass (hU5 x) (hL5 x) := by
      unfold min3 HVec.mass hU5 hL5; dsimp only [x]; omega
    have b1 := min3_le_right (a := x.mass) (b := hU8 x) (c := hL2 x) (k := v1 + v2 + v3) (by unfold hL2; dsimp only [x]; omega)
    have b2 := min3_le_right (a := x.mass) (b := hU7 x) (c := hL3 x) (k := v1 + v2 + v3) (by unfold hL3; dsimp only [x]; omega)
    have b3 := min3_le_right (a := x.mass) (b := hU6 x) (c := hL4 x) (k := v1 + v2 + v3) (by unfold hL4; dsimp only [x]; omega)
    have b4 := min3_le_right (a := x.mass) (b := hU5 x) (c := hL5 x) (k := v1 + v2 + v3) (by unfold hL5; dsimp only [x]; omega)
    have b5 := min3_le_right (a := x.mass) (b := hU4 x) (c := hL6 x) (k := v1 + v2 + v3) (by unfold hL6; dsimp only [x]; omega)
    have b6 := min3_le_mid   (a := x.mass) (b := hU3 x) (c := hL7 x) (k := v1 + v2 + v3) (by unfold hU3; dsimp only [x]; omega)
    have b7 := min3_le_mid   (a := x.mass) (b := hU2 x) (c := hL8 x) (k := v1 + v2 + v3) (by unfold hU2; dsimp only [x]; omega)
    have b8 := min3_le_mid   (a := x.mass) (b := hU1 x) (c := hL9 x) (k := v1 + v2 + v3) (by unfold hU1; dsimp only [x]; omega)
    omega
  have hstep : homogStep x =
      ⟨(HC1 x - HC2 x) + HC8 x, (HC2 x - HC3 x) + (HC7 x - HC8 x),
       (HC3 x - HC4 x) + (HC6 x - HC7 x), (HC4 x - HC5 x) + (HC5 x - HC6 x), x.mass - HC1 x⟩ := rfl
  change homogStep x = face2Step v1 v2 v3 u
  rw [hstep, e1, e2, e3, e4, e5, e6, e7, e8]
  dsimp only [x, HVec.mass, face2Step]
  simp only [HVec.mk.injEq]
  refine ⟨by omega, by omega, trivial, trivial, by omega⟩

/-! ## Section 3: Global Second Lyapunov Law Over All of `Z` -/

/-- **Theorem Z2 (Global Second Lyapunov Law on `Z`).**
For EVERY `x ∈ ℕ⁵` preserving `u` (`(homogStep x).u = x.u`), `min x.v1 (2 * x.u)` is
monotone non-decreasing — with ZERO cone hypothesis! -/
theorem homogStep_second_lyapunov_global (x : HVec) (hu : (homogStep x).u = x.u) :
    min x.v1 (2 * x.u) ≤ min (homogStep x).v1 (2 * x.u) := by
  rcases homogStep_u_eq_faces x hu with hC | ⟨hv4, h3⟩ | ⟨hv4, hv3, h2⟩ | ⟨hv4, hv3, hv2, h1⟩ | ⟨hv4, hv3, hv2, hv1⟩
  · exact (homogStep_second_lyapunov x hC).2.2
  · cases x; simp only at hv4 h3; subst hv4
    rw [homogStep_face2 _ _ _ _ h3]; dsimp only [face2Step]; omega
  · cases x; simp only at hv4 hv3 h2; subst hv4; subst hv3
    rw [homogStep_face3 _ _ _ h2]; dsimp only; omega
  · cases x; simp only at hv4 hv3 hv2 h1; subst hv4; subst hv3; subst hv2
    rw [homogStep_face4 _ _ h1]; dsimp only; omega
  · cases x; simp only at hv4 hv3 hv2 hv1; subst hv4; subst hv3; subst hv2; subst hv1
    rw [homogStep_face5]; omega

/-! ## Section 4: Periodic Orbit Invariants & Constructive Exit-Step Lemma -/

theorem periodic_u_const (x : HVec) (L : Nat) (hL : 0 < L) (hper : homogIter L x = x) :
    ∀ t : Nat, (homogIter t x).u = x.u := by
  intro t
  have h1 : (homogIter t x).u ≤ x.u := homogIter_u_le t x
  have hmul : t ≤ (t + 1) * L := by
    have := Nat.mul_le_mul_left (t + 1) hL; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmul
  have h2 : (homogIter ((t + 1) * L) x).u ≤ (homogIter t x).u := by
    rw [hd, homogIter_add t d x]; exact homogIter_u_le d (homogIter t x)
  rw [homogIter_mul_period L (t + 1) x hper] at h2
  omega

theorem periodic_min_v1_const (x : HVec) (L : Nat) (hL : 0 < L) (hper : homogIter L x = x) :
    ∀ t : Nat, min (homogIter t x).v1 (2 * x.u) = min x.v1 (2 * x.u) := by
  have hu := periodic_u_const x L hL hper
  have hstep : ∀ t : Nat, min (homogIter t x).v1 (2 * x.u) ≤ min (homogIter (t + 1) x).v1 (2 * x.u) := by
    intro t
    have h1 : homogIter (t + 1) x = homogStep (homogIter t x) := by rw [homogIter_add t 1 x]; rfl
    have hut : (homogStep (homogIter t x)).u = (homogIter t x).u := by
      rw [← h1, hu (t + 1), hu t]
    have hly := homogStep_second_lyapunov_global (homogIter t x) hut
    rw [hu t, ← h1] at hly
    exact hly
  have hmono : ∀ a d : Nat, min (homogIter a x).v1 (2 * x.u) ≤ min (homogIter (a + d) x).v1 (2 * x.u) := by
    intro a d
    induction d with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have : a + (k + 1) = (a + k) + 1 := by omega
      rw [this]
      exact Nat.le_trans ih (hstep (a + k))
  intro t
  have h1 : min x.v1 (2 * x.u) ≤ min (homogIter t x).v1 (2 * x.u) := by
    simpa [homogIter] using hmono 0 t
  have hmul : t ≤ (t + 1) * L := by
    have := Nat.mul_le_mul_left (t + 1) hL; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmul
  have h2 : min (homogIter t x).v1 (2 * x.u) ≤ min (homogIter ((t + 1) * L) x).v1 (2 * x.u) := by
    rw [hd]; exact hmono t d
  rw [homogIter_mul_period L (t + 1) x hper] at h2
  omega

theorem periodic_shift (x : HVec) (L k : Nat) (hper : homogIter L x = x) :
    homogIter L (homogIter k x) = homogIter k x := by
  rw [← homogIter_add k L x, Nat.add_comm k L, homogIter_add L k x, hper]

theorem periodic_transfer_period (x : HVec) (L k p : Nat) (hL : 0 < L)
    (hper : homogIter L x = x) (hp : homogIter p (homogIter k x) = homogIter k x) :
    homogIter p x = x := by
  have hk : k ≤ k * L := Nat.le_mul_of_pos_right k hL
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have hback : homogIter m (homogIter k x) = x := by
    rw [← homogIter_add k m x, ← hm]
    exact homogIter_mul_period L k x hper
  calc homogIter p x
      = homogIter p (homogIter m (homogIter k x)) := by rw [hback]
    _ = homogIter (m + p) (homogIter k x) := by rw [← homogIter_add m p]
    _ = homogIter (p + m) (homogIter k x) := by rw [Nat.add_comm]
    _ = homogIter m (homogIter p (homogIter k x)) := by rw [homogIter_add p m]
    _ = homogIter m (homogIter k x) := by rw [hp]
    _ = x := hback

theorem exists_exit_step (P : Nat → Prop) [DecidablePred P] (a d : Nat)
    (ha : P a) (hnd : ¬ P (a + d)) :
    ∃ k : Nat, a ≤ k ∧ k < a + d ∧ P k ∧ ¬ P (k + 1) := by
  induction d with
  | zero => exact absurd ha hnd
  | succ m ih =>
    by_cases hm : P (a + m)
    · exact ⟨a + m, by omega, by omega, hm, by simpa [Nat.add_assoc] using hnd⟩
    · obtain ⟨k, hk1, hk2, hpk, hnpk⟩ := ih hm
      exact ⟨k, hk1, by omega, hpk, hnpk⟩

/-! ## Section 5: Exact Exit-From-`C` Classification & 5-Step Algebraic Closures -/

theorem fastStep_exit_C_iff (y : HVec) (hu : 0 < y.u) (_hv4 : 2 * y.u ≤ y.v4)
    (hz : (fastStep y).v4 = 0) :
    (y.v1 = 0 ∧ y.v2 + y.v3 = 2 * y.u) ∨
    (y.v1 = 0 ∧ y.v2 = 0 ∧ 2 * y.u ≤ y.v3) ∨
    (y.v3 = 0 ∧ y.v2 = 2 * y.u) := by
  dsimp only [fastStep] at hz
  omega

/-- Unique period-2 exterior-crossing bridge `(0, 2u, 0, 2u, u) ↔ (0, 2u, 2u, 0, u)`. -/
theorem bridge_period2_steps (u : Nat) :
    homogStep ⟨0, 2 * u, 0, 2 * u, u⟩ = ⟨0, 2 * u, 2 * u, 0, u⟩ ∧
    homogStep ⟨0, 2 * u, 2 * u, 0, u⟩ = ⟨0, 2 * u, 0, 2 * u, u⟩ := by
  constructor
  · rw [homogStep_eq_fastStep _ (Nat.le_refl _)]
    dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rw [homogStep_face2 _ _ _ _ (Nat.le_refl _)]
    dsimp only [face2Step]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- Unique period-3 exterior-crossing bridge
`(2u, 2u, 0, 2u, u) → (2u, 0, 4u, 0, u) → (2u, 0, 2u, 2u, u) → (2u, 2u, 0, 2u, u)`. -/
theorem bridge_period3_steps (u : Nat) :
    homogStep ⟨2 * u, 2 * u, 0, 2 * u, u⟩ = ⟨2 * u, 0, 4 * u, 0, u⟩ ∧
    homogStep ⟨2 * u, 0, 4 * u, 0, u⟩ = ⟨2 * u, 0, 2 * u, 2 * u, u⟩ ∧
    homogStep ⟨2 * u, 0, 2 * u, 2 * u, u⟩ = ⟨2 * u, 2 * u, 0, 2 * u, u⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [homogStep_eq_fastStep _ (Nat.le_refl _)]
    dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rw [homogStep_face2 _ _ _ _ (by omega)]
    dsimp only [face2Step]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rw [homogStep_eq_fastStep _ (Nat.le_refl _)]
    dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem c2_step3_in_reg (v1 v4 u : Nat) (h1 : 2 * u ≤ v1) (h4 : 2 * u ≤ v4)
    (h6 : 6 * u ≤ v1 + v4) :
    let s2 : HVec := ⟨2 * u, v4 - 2 * u, 2 * u + min (2 * u) (v1 - 2 * u),
                      v1 - min (2 * u) (v1 - 2 * u), u⟩
    2 * u ≤ (fastStep s2).v1 ∧ 2 * u ≤ (fastStep s2).v2 ∧
    2 * u ≤ (fastStep s2).v3 ∧ 2 * u ≤ (fastStep s2).v4 ∧ (fastStep s2).u = u := by
  intro s2
  dsimp only [fastStep, s2]
  refine ⟨by omega, by omega, by omega, by omega, rfl⟩

/-- **Theorem Z3 (Exact Periodic Exit-From-`C` Rigidity).**
If `y ∈ C` (`2*u ≤ y.v4, u > 0`) lies on a periodic orbit (`homogIter L y = y`) and its next step
`homogStep y` exits `C`, then `y` MUST be either `⟨0, 2*u, 0, 2*u, u⟩` (period 2) or
`⟨2*u, 2*u, 0, 2*u, u⟩` (period 3)! -/
theorem periodic_exit_C_exact (y : HVec) (L : Nat) (hL : 0 < L) (hper : homogIter L y = y)
    (hu_pos : 0 < y.u) (hyC : 2 * y.u ≤ y.v4) (hexit : ¬ (2 * y.u ≤ (homogStep y).v4)) :
    y = ⟨0, 2 * y.u, 0, 2 * y.u, y.u⟩ ∨ y = ⟨2 * y.u, 2 * y.u, 0, 2 * y.u, y.u⟩ := by
  have hu_const := periodic_u_const y L hL hper
  have hmin_const := periodic_min_v1_const y L hL hper
  have hy_fast : homogStep y = fastStep y := homogStep_eq_fastStep y hyC
  have hz_u : (homogStep (homogStep y)).u = (homogStep y).u := by
    have h1 : homogStep y = homogIter 1 y := rfl
    have h2 : homogStep (homogStep y) = homogIter 2 y := rfl
    rw [h2, h1, hu_const 2, hu_const 1]
  have hz_v4_zero : (fastStep y).v4 = 0 := by
    have hface := homogStep_u_eq_faces (homogStep y) hz_u
    have hy1u : (homogStep y).u = y.u := hu_const 1
    rw [hy1u] at hface
    rw [← hy_fast]
    rcases hface with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hexit
    · exact h
    · exact h
    · exact h
    · exact h
  have hsec := (homogStep_second_lyapunov y hyC).2.1
  have hv4_if_small : y.v1 < 2 * y.u → y.v4 = 2 * y.u := by
    intro hv1
    have hm1 := hmin_const 1
    change min (homogStep y).v1 (2 * y.u) = min y.v1 (2 * y.u) at hm1
    rw [hsec] at hm1
    omega
  rcases fastStep_exit_C_iff y hu_pos hyC hz_v4_zero with ⟨hv1, h23⟩ | ⟨hv1, hv2, h3⟩ | ⟨hv3, hv2⟩
  · -- Exit Case A: y.v1 = 0 ∧ y.v2 + y.v3 = 2*u → y.v4 = 2*u, homogStep y = ⟨0,2u,2u,0,u⟩ (period 2)!
    have hv4eq : y.v4 = 2 * y.u := hv4_if_small (by omega)
    have hstep1 : homogStep y = ⟨0, 2 * y.u, 2 * y.u, 0, y.u⟩ := by
      rw [hy_fast]; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨hb1, hb2⟩ := bridge_period2_steps y.u
    have hp2_step : homogIter 2 (homogIter 1 y) = homogIter 1 y := by
      change homogStep (homogStep (homogStep y)) = homogStep y
      rw [hstep1, hb2, hb1]
    have hp2_y : homogIter 2 y = y := periodic_transfer_period y L 1 2 hL hper hp2_step
    have hy2 : homogIter 2 y = ⟨0, 2 * y.u, 0, 2 * y.u, y.u⟩ := by
      change homogStep (homogStep y) = _; rw [hstep1, hb2]
    left; rw [← hp2_y, hy2]
  · -- Exit Case B: y.v1 = 0 ∧ y.v2 = 0 ∧ 2*u ≤ y.v3 → y.v4 = 2*u
    have hv4eq : y.v4 = 2 * y.u := hv4_if_small (by omega)
    have hyeq : y = ⟨0, 0, y.v3, 2 * y.u, y.u⟩ := by
      cases y; simp only at hv1 hv2 hv4eq; subst hv1; subst hv2; subst hv4eq; rfl
    have hs1 : homogStep y = ⟨0, 2 * y.u, y.v3, 0, y.u⟩ := by
      rw [hy_fast]; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hs2 : homogIter 2 y = ⟨0, 2 * y.u, y.v3 - 2 * y.u, 2 * y.u, y.u⟩ := by
      change homogStep (homogStep y) = _
      rw [hs1, homogStep_face2 _ _ _ _ h3]
      dsimp only [face2Step]; simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    by_cases hc1 : y.v3 = 2 * y.u
    · -- y = ⟨0, 0, 2u, 2u, u⟩ -> homogStep y = ⟨0, 2u, 2u, 0, u⟩ -> homogIter 2 y = ⟨0, 2u, 0, 2u, u⟩
      -- Period 2 on homogStep y forces y = ⟨0, 2u, 0, 2u, u⟩, contradicting y.v2 = 0 (since u > 0)!
      obtain ⟨hb1, hb2⟩ := bridge_period2_steps y.u
      have hs1' : homogStep y = ⟨0, 2 * y.u, 2 * y.u, 0, y.u⟩ := by rw [hs1, hc1]
      have hp2_s : homogIter 2 (homogIter 1 y) = homogIter 1 y := by
        change homogStep (homogStep (homogStep y)) = homogStep y
        rw [hs1', hb2, hb1]
      have hp2_y := periodic_transfer_period y L 1 2 hL hper hp2_s
      have : y.v2 = 2 * y.u := by
        have h2 : homogIter 2 y = ⟨0, 2 * y.u, 0, 2 * y.u, y.u⟩ := by
          change homogStep (homogStep y) = _; rw [hs1', hb2]
        rw [← hp2_y, h2]
      omega
    · by_cases hc2 : y.v3 < 4 * y.u
      · -- 2*u < y.v3 < 4*u → (homogIter 3 y).v4 ∈ (0, 2*u) → (homogIter 4 y).u < u!
        have hs3 : homogIter 3 y = ⟨0, y.v3, 4 * y.u - y.v3, y.v3 - 2 * y.u, y.u⟩ := by
          change homogStep (homogIter 2 y) = _
          rw [hs2, homogStep_eq_fastStep _ (Nat.le_refl _)]
          dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hdrop : (homogIter 4 y).u < y.u := by
          change (homogStep (homogIter 3 y)).u < y.u
          rw [hs3]
          exact homogStep_u_lt_of_mid_v4 _ (by dsimp only; omega) (by dsimp only; omega)
        have h4u := hu_const 4; omega
      · by_cases hc3 : y.v3 = 4 * y.u
        · -- y.v3 = 4*u → homogIter 2 y = ⟨0, 2u, 2u, 2u, u⟩ (period 2 inside C) → forces y.v2 ≥ 2*u, contra!
          have hs2' : homogIter 2 y = ⟨0, 2 * y.u, 2 * y.u, 2 * y.u, y.u⟩ := by
            rw [hs2, hc3]; simp only [HVec.mk.injEq, true_and, and_true]; omega
          have hs3 : homogIter 3 y = ⟨0, 4 * y.u, 0, 2 * y.u, y.u⟩ := by
            change homogStep (homogIter 2 y) = _
            rw [hs2', homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
            refine ⟨by omega, by omega, by omega, by omega⟩
          have hs4 : homogIter 4 y = homogIter 2 y := by
            change homogStep (homogIter 3 y) = _
            rw [hs3, hs2', homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
            refine ⟨by omega, by omega, by omega, by omega⟩
          have hp2_2 : homogIter 2 (homogIter 2 y) = homogIter 2 y := by
            rw [← homogIter_add 2 2 y]; exact hs4
          have hp2_y := periodic_transfer_period y L 2 2 hL hper hp2_2
          have : y.v2 = 2 * y.u := by rw [← hp2_y, hs2']
          omega
        · -- y.v3 > 4*u → (homogIter 4 y).v4 > 2*u → (homogIter 5 y).v1 > 0, contra min(v1,2u) = 0!
          have hs3 : homogIter 3 y = ⟨0, 4 * y.u, y.v3 - 4 * y.u, 2 * y.u, y.u⟩ := by
            change homogStep (homogIter 2 y) = _
            rw [hs2, homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
            refine ⟨by omega, by omega, by omega, by omega⟩
          have hs4_v4 : 2 * y.u < (homogIter 4 y).v4 ∧ (homogIter 4 y).u = y.u := by
            change 2 * y.u < (homogStep (homogIter 3 y)).v4 ∧ (homogStep (homogIter 3 y)).u = y.u
            rw [hs3, homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; refine ⟨by omega, rfl⟩
          have hs5_v1 : 0 < (homogIter 5 y).v1 := by
            change 0 < (homogStep (homogIter 4 y)).v1
            have h4C : 2 * (homogIter 4 y).u ≤ (homogIter 4 y).v4 := by omega
            have hsec4 := (homogStep_second_lyapunov (homogIter 4 y) h4C).2.1
            rw [hsec4, hs4_v4.2]; omega
          have hm5 := hmin_const 5
          omega
  · -- Exit Case C: y.v3 = 0 ∧ y.v2 = 2*u
    by_cases hv1 : y.v1 < 2 * y.u
    · have hv4eq : y.v4 = 2 * y.u := hv4_if_small hv1
      by_cases hv10 : y.v1 = 0
      · left; cases y; simp only at hv10 hv2 hv3 hv4eq; subst hv10; subst hv2; subst hv3; subst hv4eq; rfl
      · -- Exit Case C1: 0 < y.v1 < 2*u → drops u at step 4!
        have hs1 : homogStep y = ⟨y.v1, 2 * y.u - y.v1, 2 * y.u + y.v1, 0, y.u⟩ := by
          rw [hy_fast]; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hs2 : homogIter 2 y = ⟨y.v1, 2 * y.u - y.v1, y.v1, 2 * y.u, y.u⟩ := by
          change homogStep (homogStep y) = _
          rw [hs1, homogStep_face2 _ _ _ _ (by omega)]
          dsimp only [face2Step]; simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hs3 : (homogIter 3 y).v4 = y.v1 ∧ (homogIter 3 y).u = y.u := by
          change (homogStep (homogIter 2 y)).v4 = _ ∧ (homogStep (homogIter 2 y)).u = _
          rw [hs2, homogStep_eq_fastStep _ (Nat.le_refl _)]
          dsimp only [fastStep]; refine ⟨by omega, rfl⟩
        have hdrop : (homogIter 4 y).u < y.u := by
          change (homogStep (homogIter 3 y)).u < y.u
          have := homogStep_u_lt_of_mid_v4 (homogIter 3 y) (by omega) (by omega)
          rw [hs3.2] at this; exact this
        have h4u := hu_const 4; omega
    · -- Exit Case C2: 2*u ≤ y.v1 ∧ 2*u ≤ y.v4
      by_cases hsum4 : y.v1 + y.v4 = 4 * y.u
      · right
        have hv1eq : y.v1 = 2 * y.u := by omega
        have hv4eq : y.v4 = 2 * y.u := by omega
        cases y; simp only at hv1eq hv2 hv3 hv4eq; subst hv1eq; subst hv2; subst hv3; subst hv4eq; rfl
      · have hs1 : homogStep y = ⟨y.v4, y.v1 - 2 * y.u, 4 * y.u, 0, y.u⟩ := by
          rw [hy_fast]; dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hs2 : homogIter 2 y =
            ⟨2 * y.u, y.v4 - 2 * y.u, 2 * y.u + min (2 * y.u) (y.v1 - 2 * y.u),
             y.v1 - min (2 * y.u) (y.v1 - 2 * y.u), y.u⟩ := by
          change homogStep (homogStep y) = _
          rw [hs1, homogStep_face2 _ _ _ _ (by omega)]
          dsimp only [face2Step]; simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        by_cases hsum6 : y.v1 + y.v4 < 6 * y.u
        · -- 4*u < y.v1 + y.v4 < 6*u → drops u at step 5!
          have hs2' : homogIter 2 y = ⟨2 * y.u, y.v4 - 2 * y.u, y.v1, 2 * y.u, y.u⟩ := by
            rw [hs2]; simp only [HVec.mk.injEq, true_and, and_true]; refine ⟨by omega, by omega⟩
          have hs3 : homogIter 3 y = ⟨2 * y.u, 2 * y.u, y.v1 + y.v4 - 4 * y.u, 2 * y.u, y.u⟩ := by
            change homogStep (homogIter 2 y) = _
            rw [hs2', homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; simp only [HVec.mk.injEq, and_true]
            refine ⟨by omega, by omega, by omega, by omega⟩
          have hs4 : (homogIter 4 y).v4 = y.v1 + y.v4 - 4 * y.u ∧ (homogIter 4 y).u = y.u := by
            change (homogStep (homogIter 3 y)).v4 = _ ∧ (homogStep (homogIter 3 y)).u = _
            rw [hs3, homogStep_eq_fastStep _ (Nat.le_refl _)]
            dsimp only [fastStep]; refine ⟨by omega, rfl⟩
          have hdrop : (homogIter 5 y).u < y.u := by
            change (homogStep (homogIter 4 y)).u < y.u
            have := homogStep_u_lt_of_mid_v4 (homogIter 4 y) (by omega) (by omega)
            rw [hs4.2] at this; exact this
          have h5u := hu_const 5; omega
        · -- 6*u ≤ y.v1 + y.v4 → homogIter 3 y is in RegCone (all 4 coords ≥ 2*u), contradicting y.v3 = 0!
          have hs3_reg : 2 * y.u ≤ (homogIter 3 y).v1 ∧ 2 * y.u ≤ (homogIter 3 y).v2 ∧
              2 * y.u ≤ (homogIter 3 y).v3 ∧ 2 * y.u ≤ (homogIter 3 y).v4 ∧ (homogIter 3 y).u = y.u := by
            change 2 * y.u ≤ (homogStep (homogIter 2 y)).v1 ∧
                   2 * y.u ≤ (homogStep (homogIter 2 y)).v2 ∧
                   2 * y.u ≤ (homogStep (homogIter 2 y)).v3 ∧
                   2 * y.u ≤ (homogStep (homogIter 2 y)).v4 ∧
                   (homogStep (homogIter 2 y)).u = y.u
            rw [homogStep_eq_fastStep (homogIter 2 y) (by rw [hs2]; dsimp only; omega), hs2]
            exact c2_step3_in_reg y.v1 y.v4 y.u (by omega) hyC (by omega)
          -- Regular cone is invariant under homogStep and keeps v3 ≥ 2*u forever!
          have hreg_inv : ∀ t : Nat,
              2 * y.u ≤ (homogIter t (homogIter 3 y)).v1 ∧
              2 * y.u ≤ (homogIter t (homogIter 3 y)).v2 ∧
              2 * y.u ≤ (homogIter t (homogIter 3 y)).v3 ∧
              2 * y.u ≤ (homogIter t (homogIter 3 y)).v4 ∧
              (homogIter t (homogIter 3 y)).u = y.u := by
            intro t
            induction t with
            | zero => exact hs3_reg
            | succ k ih =>
              obtain ⟨a1, a2, a3, a4, au⟩ := ih
              have hst : homogIter (k + 1) (homogIter 3 y) = homogStep (homogIter k (homogIter 3 y)) := by
                rw [homogIter_add k 1]; rfl
              rw [hst, homogStep_regular_cone _ (by rw [au]; exact a1) (by rw [au]; exact a2)
                    (by rw [au]; exact a3) (by rw [au]; exact a4)]
              exact ⟨a4, a1, a3, a2, au⟩
          have h3le : 3 ≤ 3 * L := Nat.le_mul_of_pos_right 3 hL
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3le
          have hback : homogIter m (homogIter 3 y) = y := by
            rw [← homogIter_add 3 m y, ← hm]
            exact homogIter_mul_period L 3 y hper
          have hv3_ge := (hreg_inv m).2.2.1
          rw [hback] at hv3_ge
          omega

/-! ## Section 6: Exterior-Point 3-Step Entry Into `C` or Fixed Point -/

/-- Any periodic point `z` with `z.v4 = 0` and `z.u > 0` either is a fixed point (or reaches a fixed
point within 2 steps, hence `homogStep z = z`), or enters `C = {2*u ≤ v4}` within `≤ 3` steps! -/
theorem periodic_v4_zero_fixed_or_enters_C (z : HVec) (L : Nat) (hL : 0 < L)
    (hper : homogIter L z = z) (hu_pos : 0 < z.u) (hv4 : z.v4 = 0) :
    homogStep z = z ∨ ∃ r : Nat, r ≤ 3 ∧ 2 * z.u ≤ (homogIter r z).v4 := by
  have hu := periodic_u_const z L hL hper
  have hz_u : (homogStep z).u = z.u := hu 1
  rcases homogStep_u_eq_faces z hz_u with hC | ⟨_, h3⟩ | ⟨_, hv3, h2⟩ | ⟨_, hv3, hv2, h1⟩ | ⟨_, hv3, hv2, hv1⟩
  · omega
  · -- Face 2: z = ⟨v1, v2, v3, 0, u⟩ with 2*u ≤ v3
    have hs1 : homogStep z = face2Step z.v1 z.v2 z.v3 z.u := by
      cases z; simp only at hv4 h3; subst hv4; exact homogStep_face2 _ _ _ _ h3
    by_cases h12_0 : z.v1 + z.v2 = 0
    · left
      rw [hs1]; dsimp only [face2Step]; cases z; simp only at hv4 h3 h12_0; subst hv4
      simp only [HVec.mk.injEq, and_true]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · by_cases h12_lt : z.v1 + z.v2 < 2 * z.u
      · exfalso
        have hmid : 0 < (homogStep z).v4 ∧ (homogStep z).v4 < 2 * z.u := by
          rw [hs1]; dsimp only [face2Step]; refine ⟨by omega, by omega⟩
        have hdrop : (homogIter 2 z).u < z.u := by
          change (homogStep (homogStep z)).u < z.u
          have hu1 : (homogStep z).u = z.u := hu 1
          have := homogStep_u_lt_of_mid_v4 (homogStep z) hmid.1 (by rw [hu1]; exact hmid.2)
          rw [hu1] at this; exact this
        have h2u := hu 2; omega
      · right; refine ⟨1, by omega, ?_⟩
        change 2 * z.u ≤ (homogStep z).v4
        rw [hs1]; dsimp only [face2Step]; omega
  · -- Face 3: z = ⟨v1, v2, 0, 0, u⟩ with 2*u ≤ v2
    have hs1 : homogStep z =
        ⟨min z.v1 (2 * z.u), max z.v1 (2 * z.u) - min z.v1 (2 * z.u),
         min z.v1 (2 * z.u), z.v2 - 2 * z.u, z.u⟩ := by
      cases z; simp only at hv4 hv3 h2; subst hv4; subst hv3; exact homogStep_face3 _ _ _ h2
    by_cases hv2_eq : z.v2 = 2 * z.u
    · by_cases hv1_0 : z.v1 = 0
      · left; rw [hs1]; cases z; simp only at hv4 hv3 hv2_eq hv1_0
        subst hv4; subst hv3; subst hv1_0; subst hv2_eq
        simp only [HVec.mk.injEq, and_true]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · by_cases hv1_lt : z.v1 < 2 * z.u
        · exfalso
          have hdrop : (homogIter 2 z).u < z.u := by
            change (homogStep (homogStep z)).u < z.u
            rw [hs1]
            exact homogStep_u_lt_of_mid_v3 _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          have h2u := hu 2; omega
        · -- 2*u ≤ z.v1, z.v2 = 2*u → homogStep z = ⟨2*u, z.v1 - 2*u, 2*u, 0, u⟩ (Face 2 with v1' ≥ 2*u!)
          right; refine ⟨2, by omega, ?_⟩
          change 2 * z.u ≤ (homogStep (homogStep z)).v4
          rw [hs1]
          have h1eq : (⟨min z.v1 (2 * z.u), max z.v1 (2 * z.u) - min z.v1 (2 * z.u),
              min z.v1 (2 * z.u), z.v2 - 2 * z.u, z.u⟩ : HVec) = ⟨2 * z.u, z.v1 - 2 * z.u, 2 * z.u, 0, z.u⟩ := by
            simp only [HVec.mk.injEq, and_true]; refine ⟨by omega, by omega, by omega, by omega⟩
          rw [h1eq, homogStep_face2 _ _ _ _ (Nat.le_refl _)]
          dsimp only [face2Step]; omega
    · by_cases hv2_lt : z.v2 < 4 * z.u
      · exfalso
        have hdrop : (homogIter 2 z).u < z.u := by
          change (homogStep (homogStep z)).u < z.u
          rw [hs1]
          exact homogStep_u_lt_of_mid_v4 _ (by dsimp only; omega) (by dsimp only; omega)
        have h2u := hu 2; omega
      · right; refine ⟨1, by omega, ?_⟩
        change 2 * z.u ≤ (homogStep z).v4
        rw [hs1]; dsimp only; omega
  · -- Face 4: z = ⟨v1, 0, 0, 0, u⟩ with 2*u ≤ v1
    have hs1 : homogStep z = ⟨2 * z.u, z.v1 - 2 * z.u, 0, 0, z.u⟩ := by
      cases z; simp only at hv4 hv3 hv2 h1; subst hv4; subst hv3; subst hv2
      exact homogStep_face4 _ _ h1
    by_cases hv1_eq : z.v1 = 2 * z.u
    · left; rw [hs1]; cases z; simp only at hv4 hv3 hv2 hv1_eq
      subst hv4; subst hv3; subst hv2; subst hv1_eq
      simp only [HVec.mk.injEq, and_true, true_and]; omega
    · by_cases hv1_lt : z.v1 < 4 * z.u
      · exfalso
        have hdrop : (homogIter 2 z).u < z.u := by
          change (homogStep (homogStep z)).u < z.u
          rw [hs1]
          exact homogStep_u_lt_of_mid_v2 _ rfl rfl (by dsimp only; omega) (by dsimp only; omega)
        have h2u := hu 2; omega
      · -- z.v1 ≥ 4*u → homogStep z = ⟨2*u, z.v1 - 2*u, 0, 0, u⟩ (Face 3!)
        have hs2 : homogIter 2 z = ⟨2 * z.u, 0, 2 * z.u, z.v1 - 4 * z.u, z.u⟩ := by
          change homogStep (homogStep z) = _
          rw [hs1, homogStep_face3 _ _ _ (by omega)]
          simp only [HVec.mk.injEq, and_true]
          refine ⟨by omega, by omega, by omega, by omega⟩
        by_cases hv1_eq4 : z.v1 = 4 * z.u
        · -- homogIter 2 z = ⟨2*u, 0, 2*u, 0, u⟩ (Face 2 with v1+v2 = 2*u) → homogIter 3 z ∈ C!
          right; refine ⟨3, by omega, ?_⟩
          change 2 * z.u ≤ (homogStep (homogIter 2 z)).v4
          have hs2' : homogIter 2 z = ⟨2 * z.u, 0, 2 * z.u, 0, z.u⟩ := by
            rw [hs2, hv1_eq4]; simp only [HVec.mk.injEq, true_and, and_true]; omega
          rw [hs2', homogStep_face2 _ _ _ _ (Nat.le_refl _)]
          dsimp only [face2Step]; omega
        · by_cases hv1_lt6 : z.v1 < 6 * z.u
          · exfalso
            have hdrop : (homogIter 3 z).u < z.u := by
              change (homogStep (homogIter 2 z)).u < z.u
              rw [hs2]
              exact homogStep_u_lt_of_mid_v4 _ (by dsimp only; omega) (by dsimp only; omega)
            have h3u := hu 3; omega
          · right; refine ⟨2, by omega, ?_⟩
            rw [hs2]; dsimp only; omega
  · -- Face 5: z = ⟨0, 0, 0, 0, u⟩ (fixed point!)
    left; cases z; simp only at hv4 hv3 hv2 hv1
    subst hv4; subst hv3; subst hv2; subst hv1
    exact homogStep_face5 _

/-! ## Section 7: Headline Theorems G1, G2, and G3 -/

/-- Helper: constructive scan for whether every step `t < L` stays in `C = {2*u ≤ v4}`. -/
def allInConeRange (x : HVec) : Nat → Bool
  | 0 => true
  | n + 1 => decide (2 * x.u ≤ (homogIter n x).v4) && allInConeRange x n

theorem allInConeRange_true_iff (x : HVec) (n : Nat) :
    allInConeRange x n = true ↔ ∀ t < n, 2 * x.u ≤ (homogIter t x).v4 := by
  induction n with
  | zero => simp [allInConeRange]
  | succ k ih =>
    simp only [allInConeRange, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨hk, hlt⟩ t ht
      by_cases hteq : t = k
      · rw [hteq]; exact hk
      · exact hlt t (by omega)
    · intro h
      exact ⟨h k (by omega), fun t ht => h t (by omega)⟩

theorem allInConeRange_false_exists (x : HVec) (n : Nat) (h : allInConeRange x n = false) :
    ∃ t < n, ¬ (2 * x.u ≤ (homogIter t x).v4) := by
  induction n with
  | zero => simp [allInConeRange] at h
  | succ k ih =>
    simp only [allInConeRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases h with hk | hk
    · exact ⟨k, by omega, hk⟩
    · obtain ⟨t, ht, hnt⟩ := ih hk
      exact ⟨t, by omega, hnt⟩

theorem homogIter_mod_period (x : HVec) (L t : Nat) (_hL : 0 < L) (hper : homogIter L x = x) :
    homogIter t x = homogIter (t % L) x := by
  have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
  calc homogIter t x
      = homogIter (t / L * L + t % L) x := by rw [Nat.mul_comm, hdiv]
    _ = homogIter (t % L) (homogIter (t / L * L) x) := by rw [homogIter_add]
    _ = homogIter (t % L) x := by rw [homogIter_mul_period L (t / L) x hper]

/-- **Theorem G1 (UNCONDITIONAL GLOBAL 5D HOMOGENEOUS KAPREKAR PERIOD DICHOTOMY).**
For EVERY `x ∈ ℕ⁵` and EVERY period `L > 0`, with ZERO cone hypothesis:
**`homogIter L x = x → homogIter 2 x = x ∨ homogIter 3 x = x`**.
All minimal periods `≥ 4` are strictly impossible everywhere in `ℕ⁵`! -/
theorem homogStep_global_unconditional_period_dichotomy (x : HVec) (L : Nat) (hL : 0 < L)
    (hper : homogIter L x = x) :
    homogIter 2 x = x ∨ homogIter 3 x = x := by
  have hu := periodic_u_const x L hL hper
  cases hall : allInConeRange x L
  · -- Some point on the orbit lies outside `C = {2*u ≤ v4}`!
    obtain ⟨t0, _ht0L, hnotC⟩ := allInConeRange_false_exists x L hall
    have hu_pos : 0 < x.u := by omega
    let z := homogIter t0 x
    have hz_per : homogIter L z = z := periodic_shift x L t0 hper
    have hz_u : z.u = x.u := hu t0
    have hz_step_u : (homogStep z).u = z.u := by
      have : homogStep z = homogIter (t0 + 1) x := by
        change homogStep (homogIter t0 x) = _; rw [homogIter_add t0 1 x]; rfl
      rw [this, hu (t0 + 1), hz_u]
    have hz_v4 : z.v4 = 0 := by
      rcases homogStep_u_eq_faces z hz_step_u with hC | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [hz_u] at hC; exact absurd hC hnotC
      · exact h
      · exact h
      · exact h
      · exact h
    rcases periodic_v4_zero_fixed_or_enters_C z L hL hz_per (by omega) hz_v4 with hfix | ⟨r, _hr3, hinC⟩
    · -- Fixed point `homogStep z = z` → period 2 on `z` → period 2 on `x`!
      have hp2z : homogIter 2 z = z := by change homogStep (homogStep z) = z; rw [hfix, hfix]
      exact Or.inl (periodic_transfer_period x L t0 2 hL hper hp2z)
    · -- Orbit hits `C` at `homogIter r z` and returns to `z ∉ C` at `homogIter L z` (or `r*L`):
      -- Find an explicit exit step `y ∈ C` with `homogStep y ∉ C` constructively!
      have hd_pos : r < (r + 1) * L := by
        have := Nat.mul_le_mul_left (r + 1) hL; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hd_pos)
      have hnot_end : ¬ (2 * z.u ≤ (homogIter (r + d) z).v4) := by
        rw [← hd, homogIter_mul_period L (r + 1) z hz_per, hz_v4]; omega
      obtain ⟨k, _hk1, _hk2, hk_in, hk_out⟩ :=
        exists_exit_step (fun t => 2 * z.u ≤ (homogIter t z).v4) r d hinC hnot_end
      let y := homogIter k z
      have hy_per : homogIter L y = y := periodic_shift z L k hz_per
      have hy_u : y.u = z.u := periodic_u_const z L hL hz_per k
      have hy_step : homogStep y = homogIter (k + 1) z := by
        change homogStep (homogIter k z) = _; rw [homogIter_add k 1 z]; rfl
      have hy_exact := periodic_exit_C_exact y L hL hy_per (by omega)
        (by rw [hy_u]; exact hk_in) (by rw [hy_u, hy_step]; exact hk_out)
      rcases hy_exact with hy2 | hy3
      · obtain ⟨hb1, hb2⟩ := bridge_period2_steps y.u
        have hp2y : homogIter 2 y = y := by
          change homogStep (homogStep y) = y
          have heq : homogStep (homogStep y) = homogStep (homogStep ⟨0, 2 * y.u, 0, 2 * y.u, y.u⟩) := by
            rw [hy2]
          rw [heq, hb1, hb2, ← hy2]
        have hp2z := periodic_transfer_period z L k 2 hL hz_per hp2y
        exact Or.inl (periodic_transfer_period x L t0 2 hL hper hp2z)
      · obtain ⟨hb1, hb2, hb3⟩ := bridge_period3_steps y.u
        have hp3y : homogIter 3 y = y := by
          change homogStep (homogStep (homogStep y)) = y
          have heq : homogStep (homogStep (homogStep y)) =
              homogStep (homogStep (homogStep ⟨2 * y.u, 2 * y.u, 0, 2 * y.u, y.u⟩)) := by
            rw [hy3]
          rw [heq, hb1, hb2, hb3, ← hy3]
        have hp3z := periodic_transfer_period z L k 3 hL hz_per hp3y
        exact Or.inr (periodic_transfer_period x L t0 3 hL hper hp3z)
  · -- Every step `t < L` stays in `C`, hence EVERY `t : Nat` stays in `C`!
    have hall' := (allInConeRange_true_iff x L).mp hall
    have hstay : ∀ t : Nat, 2 * (homogIter t x).u ≤ (homogIter t x).v4 := by
      intro t
      rw [hu t, homogIter_mod_period x L t hL hper]
      exact hall' (t % L) (Nat.mod_lt t hL)
    exact homogStep_periodic_on_u_le_v4_period_2_or_3 x L hL hper hstay

/-- Exact six-family predicate characterizing ALL periodic points of `homogStep` in `{2*u > v4}`. -/
def IsExteriorPeriodicFamily (x : HVec) : Prop :=
  x.v4 = 0 ∧ 0 < x.u ∧ (
    (x.v1 = 0 ∧ x.v2 = 0 ∧ x.v3 = 0) ∨
    (x.v1 = 2 * x.u ∧ x.v2 = 0 ∧ x.v3 = 0) ∨
    (x.v1 = 0 ∧ x.v2 = 2 * x.u ∧ x.v3 = 0) ∨
    (x.v1 = 0 ∧ x.v2 = 0 ∧ 2 * x.u ≤ x.v3) ∨
    (x.v1 = 0 ∧ x.v2 = 2 * x.u ∧ x.v3 = 2 * x.u) ∨
    (x.v1 = 2 * x.u ∧ x.v2 = 0 ∧ x.v3 = 4 * x.u)
  )

/-- **Theorem G2 (COMPLETE CLASSIFICATION OF ALL EXTERIOR PERIODIC POINTS — OPEN PROBLEM 4.2).**
For EVERY `x ∈ ℕ⁵` strictly outside the cone (`2 * x.u > x.v4`):
`x` is periodic under `homogStep` IF AND ONLY IF `x` lies in one of the six exact families
(`4` fixed-point families + the `2` unique cone-crossing bridges of periods `2` and `3`). -/
theorem homogStep_exterior_periodic_classification (x : HVec) (hext : x.v4 < 2 * x.u) :
    (∃ L : Nat, 0 < L ∧ homogIter L x = x) ↔ IsExteriorPeriodicFamily x := by
  constructor
  · rintro ⟨L, hL, hper⟩
    have hu_pos : 0 < x.u := by omega
    have hu := periodic_u_const x L hL hper
    have hx_v4 : x.v4 = 0 := by
      rcases homogStep_u_eq_faces x (hu 1) with hC | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact h
      · exact h
      · exact h
      · exact h
    rcases periodic_v4_zero_fixed_or_enters_C x L hL hper hu_pos hx_v4 with hfix | ⟨r, _hr3, hinC⟩
    · -- Fixed point with `x.v4 = 0, x.u > 0`: classify directly on the 4 exterior faces!
      refine ⟨hx_v4, hu_pos, ?_⟩
      rcases homogStep_u_eq_faces x (hu 1) with hC | ⟨_, h3⟩ | ⟨_, hv3, h2⟩ | ⟨_, hv3, hv2, h1⟩ | ⟨_, hv3, hv2, hv1⟩
      · omega
      · have hs1 : homogStep x = face2Step x.v1 x.v2 x.v3 x.u := by
          cases x; simp only at hx_v4 h3; subst hx_v4; exact homogStep_face2 _ _ _ _ h3
        rw [hs1] at hfix; dsimp only [face2Step] at hfix
        have hv12 : x.v1 = 0 ∧ x.v2 = 0 := by
          have h4 : (⟨min (2 * x.u) x.v1,
              max x.v1 (min (2 * x.u) (x.v1 + x.v2)) - min (2 * x.u) x.v1,
              x.v1 + x.v2 + x.v3 - max (min (2 * x.u + x.v1 + x.v2) (x.v1 + x.v2 + x.v3)) (2 * x.u + x.v1) +
                (max (min (2 * x.u + x.v1) (x.v1 + x.v2)) (min (2 * x.u) (x.v1 + x.v2 + x.v3)) -
                 max x.v1 (min (2 * x.u) (x.v1 + x.v2))),
              max (min (2 * x.u + x.v1 + x.v2) (x.v1 + x.v2 + x.v3)) (2 * x.u + x.v1) -
                max (x.v1 + x.v2) (min (2 * x.u + x.v1) (x.v1 + x.v2 + x.v3)) +
                (max (x.v1 + x.v2) (min (2 * x.u + x.v1) (x.v1 + x.v2 + x.v3)) -
                 max (min (2 * x.u + x.v1) (x.v1 + x.v2)) (min (2 * x.u) (x.v1 + x.v2 + x.v3))),
              x.u⟩ : HVec).v4 = x.v4 := congrArg HVec.v4 hfix
          dsimp only at h4; omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv12.1, hv12.2, h3⟩)))
      · have hs1 : homogStep x =
            ⟨min x.v1 (2 * x.u), max x.v1 (2 * x.u) - min x.v1 (2 * x.u),
             min x.v1 (2 * x.u), x.v2 - 2 * x.u, x.u⟩ := by
          cases x; simp only at hx_v4 hv3 h2; subst hx_v4; subst hv3; exact homogStep_face3 _ _ _ h2
        rw [hs1] at hfix
        have h3eq := congrArg HVec.v3 hfix
        have h4eq := congrArg HVec.v4 hfix
        dsimp only at h3eq h4eq
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hv3⟩))
      · have hs1 : homogStep x = ⟨2 * x.u, x.v1 - 2 * x.u, 0, 0, x.u⟩ := by
          cases x; simp only at hx_v4 hv3 hv2 h1; subst hx_v4; subst hv3; subst hv2
          exact homogStep_face4 _ _ h1
        rw [hs1] at hfix
        have h1eq := congrArg HVec.v1 hfix
        dsimp only at h1eq
        exact Or.inr (Or.inl ⟨by omega, hv2, hv3⟩)
      · exact Or.inl ⟨hv1, hv2, hv3⟩
    · -- Orbit crosses `C` → hits an exact exit point `y`, whose entire orbit has only 1 exterior point!
      have hd_pos : r < (r + 1) * L := by
        have := Nat.mul_le_mul_left (r + 1) hL; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hd_pos)
      have hnot_end : ¬ (2 * x.u ≤ (homogIter (r + d) x).v4) := by
        rw [← hd, homogIter_mul_period L (r + 1) x hper, hx_v4]; omega
      obtain ⟨k, _hk1, _hk2, hk_in, hk_out⟩ :=
        exists_exit_step (fun t => 2 * x.u ≤ (homogIter t x).v4) r d hinC hnot_end
      let y := homogIter k x
      have hy_per : homogIter L y = y := periodic_shift x L k hper
      have hy_u : y.u = x.u := hu k
      have hy_step : homogStep y = homogIter (k + 1) x := by
        change homogStep (homogIter k x) = _; rw [homogIter_add k 1 x]; rfl
      have hy_exact := periodic_exit_C_exact y L hL hy_per (by omega)
        (by rw [hy_u]; exact hk_in) (by rw [hy_u, hy_step]; exact hk_out)
      -- Express `x = homogIter m y` for `m = k*L - k`!
      have hk_le : k ≤ k * L := Nat.le_mul_of_pos_right k hL
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk_le
      have hx_from_y : homogIter m y = x := by
        rw [← homogIter_add k m x, ← hm]
        exact homogIter_mul_period L k x hper
      rcases hy_exact with hy2 | hy3
      · obtain ⟨hb1, hb2⟩ := bridge_period2_steps y.u
        have hp2y : homogIter 2 y = y := by
          change homogStep (homogStep y) = y
          have heq : homogStep (homogStep y) = homogStep (homogStep ⟨0, 2 * y.u, 0, 2 * y.u, y.u⟩) := by
            rw [hy2]
          rw [heq, hb1, hb2, ← hy2]
        have hx_mod := homogIter_mod_period y 2 m (by omega) hp2y
        rw [hx_from_y] at hx_mod
        have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm2 with h0 | h1
        · rw [h0] at hx_mod; change x = y at hx_mod
          rw [hx_mod, hy2] at hx_v4; dsimp only at hx_v4; omega
        · rw [h1] at hx_mod; change x = homogStep y at hx_mod
          rw [hy2, hb1, hy_u] at hx_mod
          rw [hx_mod]; exact ⟨rfl, hu_pos, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
      · obtain ⟨hb1, hb2, hb3⟩ := bridge_period3_steps y.u
        have hp3y : homogIter 3 y = y := by
          change homogStep (homogStep (homogStep y)) = y
          have heq : homogStep (homogStep (homogStep y)) =
              homogStep (homogStep (homogStep ⟨2 * y.u, 2 * y.u, 0, 2 * y.u, y.u⟩)) := by
            rw [hy3]
          rw [heq, hb1, hb2, hb3, ← hy3]
        have hx_mod := homogIter_mod_period y 3 m (by omega) hp3y
        rw [hx_from_y] at hx_mod
        have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm3 with h0 | h1 | h2
        · rw [h0] at hx_mod; change x = y at hx_mod
          rw [hx_mod, hy3] at hx_v4; dsimp only at hx_v4; omega
        · rw [h1] at hx_mod; change x = homogStep y at hx_mod
          rw [hy3, hb1, hy_u] at hx_mod
          rw [hx_mod]; exact ⟨rfl, hu_pos, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
        · rw [h2] at hx_mod; change x = homogStep (homogStep y) at hx_mod
          rw [hy3, hb1, hb2, hy_u] at hx_mod
          rw [hx_mod] at hx_v4; dsimp only at hx_v4; omega
  · -- Converse: every state in the 6 families is explicitly periodic (of period 1, 2, or 3)!
    rintro ⟨hv4, _hupos, hfam⟩
    cases x with
    | mk v1 v2 v3 v4 u =>
      simp only at hv4 hfam; subst hv4
      rcases hfam with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨1, by omega, homogStep_face5 u⟩
      · refine ⟨1, by omega, ?_⟩
        change homogStep ⟨2 * u, 0, 0, 0, u⟩ = _
        rw [homogStep_face4 _ _ (Nat.le_refl _)]
        simp only [HVec.mk.injEq, true_and, and_true]; omega
      · refine ⟨1, by omega, ?_⟩
        change homogStep ⟨0, 2 * u, 0, 0, u⟩ = _
        rw [homogStep_face3 _ _ _ (Nat.le_refl _)]
        simp only [HVec.mk.injEq, and_true]; refine ⟨by omega, by omega, by omega, by omega⟩
      · refine ⟨1, by omega, ?_⟩
        change homogStep ⟨0, 0, v3, 0, u⟩ = _
        rw [homogStep_face2 _ _ _ _ h3]; dsimp only [face2Step]
        simp only [HVec.mk.injEq, and_true]; refine ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨hb1, hb2⟩ := bridge_period2_steps u
        exact ⟨2, by omega, by change homogStep (homogStep _) = _; rw [hb2, hb1]⟩
      · obtain ⟨hb1, hb2, hb3⟩ := bridge_period3_steps u
        exact ⟨3, by omega, by change homogStep (homogStep (homogStep _)) = _; rw [hb2, hb3, hb1]⟩

/-- **Theorem G3 (Strict Exterior Periodic Orbits Are Fixed Points Only).**
If a periodic orbit stays strictly outside `C = {2*u ≤ v4}` for all `t`, it must be a fixed point! -/
theorem homogStep_strict_exterior_orbit_fixed (x : HVec) (L : Nat) (hL : 0 < L)
    (hper : homogIter L x = x) (hst : ∀ t : Nat, (homogIter t x).v4 < 2 * (homogIter t x).u) :
    homogStep x = x := by
  have hx0 := hst 0
  have hu := periodic_u_const x L hL hper
  have hx_fam := (homogStep_exterior_periodic_classification x hx0).mp ⟨L, hL, hper⟩
  obtain ⟨hv4, hupos, hdisj⟩ := hx_fam
  cases x with
  | mk v1 v2 v3 v4 u =>
    simp only at hv4 hupos hdisj hx0
    subst hv4
    rcases hdisj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact homogStep_face5 u
    · rw [homogStep_face4 _ _ (Nat.le_refl _)]
      simp only [HVec.mk.injEq, true_and, and_true]; omega
    · rw [homogStep_face3 _ _ _ (Nat.le_refl _)]
      simp only [HVec.mk.injEq, and_true]; refine ⟨by omega, by omega, by omega, by omega⟩
    · rw [homogStep_face2 _ _ _ _ h3]; dsimp only [face2Step]
      simp only [HVec.mk.injEq, and_true]; refine ⟨by omega, by omega, by omega, by omega⟩
    · exfalso
      obtain ⟨_, hb2⟩ := bridge_period2_steps u
      have h1 := hst 1
      change (homogStep _).v4 < 2 * (homogStep _).u at h1
      rw [hb2] at h1; dsimp only at h1; omega
    · exfalso
      obtain ⟨_, hb2, _⟩ := bridge_period3_steps u
      have h1 := hst 1
      change (homogStep _).v4 < 2 * (homogStep _).u at h1
      rw [hb2] at h1; dsimp only at h1; omega

end

end KaprekarGlobal.GlobalDichotomy
