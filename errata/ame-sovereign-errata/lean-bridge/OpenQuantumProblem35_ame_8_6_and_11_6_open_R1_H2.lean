-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators

/-!
# Proof of Unsolved LTS Reduction Steps `OpenQuantumProblem35.ame_8_6_open.R1.H2` & `ame_11_6_open.R1.H2`

Original independent proof of the **General Qudit Heisenberg–Weyl Character Criterion**
(A. J. Scott, Phys. Rev. A 69, 052330, 2004, Prop. 2; F. Huber & M. Grassl, Quantum 4, 284,
2020, Thm. 1), simultaneously discharging BOTH currently unsolved LTS reduction steps:
- `OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2`
- `OMA.R_OpenQuantumProblem35_ame_11_6_open_R1.H2`
(which share the exact identical universal `H2` proposition).

Proof outline (Fourier inversion on `(ℤ/dℤ)^m`):
1. Splitting `x : Config n d` into `(u, z) : Config m d × Config (n - m) d`, the Weyl
   expectation `E(a, b)` equals `∑ u : Config m d, χ_b(u) * ρ (u +_d a) u`, where
   `χ_b(u) = ∏ i, exp(2πi b_i u_i / d)` and `ρ = reducedDensityFirst m hm ψ`.
2. For any fixed `x, y : Config m d`, define `a : Config m d` by `a_i = (x_i + d - y_i) % d`
   so that `y +_d a = x`. Multiply `E(a, b)` by `conj(χ_b(y))` and sum over all `b : Config m d`:
   ```
   ∑ b, conj(χ_b(y)) * E(a, b)
     = ∑ u, ρ (u +_d a) u * (∏ i, ∑ b_i : Fin d, exp(2πi b_i (u_i - y_i) / d))
     = (d ^ m : ℂ) * ρ x y,
   ```
   by 1D character orthogonality `∑ c : Fin d, ω^(c * (u_i - y_i)) = d * δ_{u_i, y_i}`.
3. If `x ≠ y`, then `a ≠ 0`, so `E(a, b) = 0` for all `b`, yielding `(d^m) * ρ x y = 0`, hence
   `ρ x y = 0`.
4. If `x = y`, then `a = 0`, so `E(0, b) = 0` for all `b ≠ 0`, leaving only `b = 0`, where
   `conj(χ_0(y)) * E(0, 0) = 1 * ‖ψ‖^2 = 1`, yielding `(d^m) * ρ y y = 1`, hence
   `ρ y y = (d^m : ℂ)⁻¹ = maximallyMixed m d y y`!
-/

namespace SovereignBridge.AME_Weyl_R1_H2

open scoped BigOperators
open OpenQuantumProblem35

/-- Verbatim statement of `OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2` and
`OMA.R_OpenQuantumProblem35_ame_11_6_open_R1.H2`. -/
def TargetH2 : Prop :=
  ∀ (n d m : ℕ) (hd : 2 ≤ d) (hm : m ≤ n) (ψ : StateVector n d),
    IsNormalized ψ →
    (∀ (a b : Config m d),
      (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      ∑ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then
              ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ (by omega)⟩
            else x j) = 0) →
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ

private def combineFirstEquiv {n d m : ℕ} (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst (n := n) (d := d) m hm p.1 p.2
  invFun cfg := (fun i => cfg (leftIndex hm i), fun j => cfg (rightIndex hm j))
  left_inv p := Prod.ext
    (funext fun i => combineFirst_leftIndex hm p.1 p.2 i)
    (funext fun j => combineFirst_rightIndex hm p.1 p.2 j)
  right_inv cfg := by
    funext i
    simp only [combineFirst]
    by_cases hi : i.1 < m
    · simp only [hi, dite_true, leftIndex]
    · simp only [hi, dite_false, rightIndex]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
private noncomputable def omegaD (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

private lemma exp_mul_eq_omegaD_pow (d k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) = omegaD d ^ k := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma omegaD_pow_d (d : ℕ) (hd : 0 < d) : omegaD d ^ d = 1 := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd0]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- 1D Fourier character orthogonality on `Fin d`:
`∑ c : Fin d, exp(2πi * c * u / d) * exp(-2πi * c * y / d) = if u = y then d else 0`. -/
private lemma char_orthog_1d {d : ℕ} (hd : 0 < d) (u y : Fin d) :
    (∑ c : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((c.1 * u.1 : ℕ) : ℂ)) / (d : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ)))) =
      if u = y then (d : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℤ) - (y.1 : ℤ)) / (d : ℂ))
  have hterm : ∀ c : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((c.1 * u.1 : ℕ) : ℂ)) / (d : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * y.1 : ℕ) : ℂ)) / (d : ℂ))) =
      ζ ^ c.1 := by
    intro c
    rw [← Complex.exp_add]
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d]
  by_cases huy : u = y
  · subst huy
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      simp
    simp [hζ1]
  · simp only [huy, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have h1' : (2 * Real.pi * Complex.I : ℂ) * (((u.1 : ℤ) - (y.1 : ℤ) : ℂ) / (d : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I : ℂ) * (((u.1 : ℤ) - (y.1 : ℤ) : ℂ) / (d : ℂ))
            = 2 * Real.pi * Complex.I * ((u.1 : ℤ) - (y.1 : ℤ)) / (d : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
      have h2 : (((u.1 : ℤ) - (y.1 : ℤ) : ℂ) / (d : ℂ)) = (k : ℂ) :=
        mul_left_cancel₀ hpi h1'
      have h3 : (((u.1 : ℤ) - (y.1 : ℤ) : ℂ)) = (k : ℂ) * (d : ℂ) := by
        exact (div_eq_iff hd0).mp h2
      have h4 : (u.1 : ℤ) - (y.1 : ℤ) = k * (d : ℤ) := by
        exact_mod_cast h3
      have hu := u.2; have hy := y.2
      have hne : (u.1 : ℤ) ≠ (y.1 : ℤ) := fun heq => huy (Fin.ext (by omega))
      -- Since -(d : ℤ) < u.1 - y.1 < d and u.1 - y.1 ≠ 0, k * d cannot equal u.1 - y.1!
      have hk0 : k ≠ 0 := by intro hk0; rw [hk0] at h4; omega
      rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
      · have : k * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
        omega
      · have : (d : ℤ) ≤ k * (d : ℤ) := by nlinarith
        omega
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((u.1 : ℤ) - (y.1 : ℤ)) / (d : ℂ)) =
          ((((u.1 : ℤ) - (y.1 : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hd0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((u.1 : ℤ) - (y.1 : ℤ))
    have hgeom : (∑ k ∈ Finset.range d, ζ ^ k) * (ζ - 1) = ζ ^ d - 1 := by
      simpa [mul_comm] using (geom_sum_mul ζ d)
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Multi-party character orthogonality on `Config m d = Fin m → Fin d`. -/
private lemma char_orthog_md {m d : ℕ} (hd : 0 < d) (u y : Config m d) :
    (∑ b : Config m d,
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
      (∏ i : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))))) =
      if u = y then (Fintype.card (Config m d) : ℂ) else 0 := by
  have hprod : ∀ b : Config m d,
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
      (∏ i : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) =
      ∏ i : Fin m,
        (Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ)) *
         Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin m) (c : Fin d) =>
    Complex.exp (2 * Real.pi * Complex.I * (((c.1 * (u i).1 : ℕ) : ℂ)) / (d : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (((c.1 * (y i).1 : ℕ) : ℂ)) / (d : ℂ))))]
  simp_rw [char_orthog_1d hd]
  by_cases huy : u = y
  · subst huy
    simp
  · simp only [huy, ↓reduceIte]
    have hex : ∃ i : Fin m, u i ≠ y i := by
      by_contra hall
      push Not at hall
      exact huy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **Main Theorem:** Discharges BOTH `OpenQuantumProblem35.ame_8_6_open.R1.H2` AND
`OpenQuantumProblem35.ame_11_6_open.R1.H2` completely. -/
theorem proof_ame_weyl_R1_H2 : TargetH2 := by
  intro n d m hd hm ψ hnorm hweyl
  have hd_pos : 0 < d := by omega
  let shift : Config m d → Config m d → Config m d :=
    fun u a i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩
  let E : Config m d → Config m d → ℂ := fun a b =>
    ∑ x : Config n d,
      star (ψ x) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
        ψ (fun j =>
          if hj : j.1 < m then
            ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd_pos⟩
          else x j)
  -- Express E(a, b) in terms of reducedDensityFirst:
  have hE_eq : ∀ a b : Config m d,
      E a b = ∑ u : Config m d,
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
        reducedDensityFirst (n := n) (d := d) m hm ψ (shift u a) u := by
    intro a b
    dsimp only [E]
    rw [← Fintype.sum_equiv (combineFirstEquiv hm) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [reducedDensityFirst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hshift_cfg :
        (fun j : Fin n =>
          if hj : j.1 < m then
            ⟨((combineFirst (n := n) (d := d) m hm u z j).1 + (a ⟨j.1, hj⟩).1) % d,
              Nat.mod_lt _ hd_pos⟩
          else combineFirst (n := n) (d := d) m hm u z j) =
        combineFirst (n := n) (d := d) m hm (shift u a) z := by
      funext j
      simp only [combineFirst, shift]
      by_cases hj : j.1 < m
      · simp [hj]
      · simp [hj]
    have hleft : ∀ i : Fin m, combineFirst (n := n) (d := d) m hm u z (leftIndex hm i) = u i :=
      combineFirst_leftIndex hm u z
    dsimp only [combineFirstEquiv, Equiv.coe_fn_mk]
    simp_rw [hleft]
    rw [hshift_cfg]
    ring
  -- E(0, 0) = ‖ψ‖^2 = 1
  let zCfg : Config m d := fun _ => ⟨0, hd_pos⟩
  have hE00 : E zCfg zCfg = 1 := by
    dsimp only [E, zCfg]
    have hsimp : ∀ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((0 * (x (leftIndex hm i)).1 : ℕ) : ℂ)) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then ⟨((x j).1 + 0) % d, Nat.mod_lt _ hd_pos⟩ else x j) =
        ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hx_eq : (fun j : Fin n =>
          if hj : j.1 < m then ⟨((x j).1 + 0) % d, Nat.mod_lt _ hd_pos⟩ else x j) = x := by
        funext j
        by_cases hj : j.1 < m
        · simp only [hj, dite_true, add_zero]
          exact Fin.ext (Nat.mod_eq_of_lt (x j).2)
        · simp [hj]
      rw [hx_eq]
      simp only [zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, Finset.prod_const_one,
        mul_one]
      rw [mul_comm]
      simpa [RCLike.star_def] using (RCLike.mul_conj (ψ x))
    simp_rw [hsimp]
    rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
      (isNormalized_iff_norm_sq_eq_one ψ).mp hnorm]
    simp
  -- Fourier inversion for EVERY (x, y)
  have hcard_ne : (Fintype.card (Config m d) : ℂ) ≠ 0 := by
    rw [card_config]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega))
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  let a : Config m d := fun i => ⟨((x i).1 + d - (y i).1) % d, Nat.mod_lt _ hd_pos⟩
  have hshift_y : shift y a = x := by
    funext i
    apply Fin.ext
    dsimp only [shift, a]
    have hy := (y i).2; have hx := (x i).2
    have hadd : (y i).1 + ((x i).1 + d - (y i).1) = (x i).1 + d := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  -- Evaluate the Fourier inversion sum ∑ b, conj(χ_b(y)) * E(a, b) = (d^m) * ρ x y
  have hinv :
      (∑ b : Config m d,
        (∏ i : Fin m,
          Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) *
        E a b) =
      (Fintype.card (Config m d) : ℂ) * reducedDensityFirst (n := n) (d := d) m hm ψ x y := by
    simp_rw [hE_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Config m d,
        (∑ b : Config m d,
          (∏ i : Fin m,
            Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) *
          ((∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
           reducedDensityFirst (n := n) (d := d) m hm ψ (shift u a) u)) =
        (if u = y then (Fintype.card (Config m d) : ℂ) else 0) *
          reducedDensityFirst (n := n) (d := d) m hm ψ (shift u a) u := by
      intro u
      have hre : ∀ b : Config m d,
          (∏ i : Fin m,
            Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) *
          ((∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
           reducedDensityFirst (n := n) (d := d) m hm ψ (shift u a) u) =
          ((∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
           (∏ i : Fin m,
            Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ))))) *
          reducedDensityFirst (n := n) (d := d) m hm ψ (shift u a) u := by
        intro b; ring
      simp_rw [hre, ← Finset.sum_mul, char_orthog_md hd_pos u y]
    simp_rw [hinner, ite_mul, zero_mul, Finset.sum_ite_eq']
    simp [hshift_y]
  by_cases hxy : x = y
  · subst hxy
    have ha0 : a = zCfg := by
      funext i
      apply Fin.ext
      dsimp only [a, zCfg]
      have hx := (x i).2
      have hsub : (x i).1 + d - (x i).1 = d := by omega
      rw [hsub, Nat.mod_self]
    rw [ha0] at hinv
    have hsum_single :
        (∑ b : Config m d,
          (∏ i : Fin m,
            Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (x i).1 : ℕ) : ℂ) / (d : ℂ)))) *
          E zCfg b) = 1 := by
      rw [Finset.sum_eq_single zCfg]
      · rw [hE00]
        simp [zCfg]
      · intro b _ hb
        have hne : ∃ i : Fin m, (zCfg i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hb
          funext i
          exact Fin.ext (hall i).2
        have hE0 : E zCfg b = 0 := hweyl zCfg b hne
        rw [hE0, mul_zero]
      · simp
    rw [hsum_single] at hinv
    rw [maximallyMixed_apply]
    simp only [↓reduceIte]
    exact eq_inv_of_mul_eq_one_right hinv.symm
  · have ha_ne : ∃ i : Fin m, (a i).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hxy
      have ha0 : a = zCfg := funext fun i => Fin.ext (hall i)
      rw [← hshift_y, ha0]
      funext i
      apply Fin.ext
      dsimp only [shift, zCfg]
      simp [Nat.mod_eq_of_lt (y i).2]
    have hsum0 :
        (∑ b : Config m d,
          (∏ i : Fin m,
            Complex.exp (-(2 * Real.pi * Complex.I * (((b i).1 * (y i).1 : ℕ) : ℂ) / (d : ℂ)))) *
          E a b) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases ha_ne with ⟨i, hi⟩
      have hE0 : E a b = 0 := hweyl a b ⟨i, Or.inl hi⟩
      rw [hE0, mul_zero]
    rw [hsum0] at hinv
    rw [maximallyMixed_apply]
    simp only [hxy, ↓reduceIte]
    exact (mul_eq_zero.mp hinv.symm).resolve_left hcard_ne

#print axioms proof_ame_weyl_R1_H2

end SovereignBridge.AME_Weyl_R1_H2
