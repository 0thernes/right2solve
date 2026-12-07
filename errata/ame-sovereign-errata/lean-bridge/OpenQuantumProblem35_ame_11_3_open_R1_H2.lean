-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Fintype.BigOperators

/-!
# Proof of Unsolved LTS Reduction Step `OpenQuantumProblem35.ame_11_3_open.R1.H2`

Original independent proof of the **General Scott Purity Lower Bound and Equality
Characterization** (A. J. Scott, Phys. Rev. A 69, 052330, 2004, Eq. (8)), discharging
the currently unsolved step `H2` of `OMA.R_OpenQuantumProblem35_ame_11_3_open_R1`.

Proof outline:
Let `ρ = reducedDensityFirst m hm ψ` and `N = (d ^ m : ℝ) > 0` (`1 ≤ d`).
1. Every diagonal entry `ρ x x` is a nonnegative real equal to `∑ z, ‖ψ (combine x z)‖^2`,
   so `∑ x, (ρ x x).re = ∑ x, ∑ z, ‖ψ (combine x z)‖^2 = ‖ψ‖^2 = 1` (by `IsNormalized ψ`).
2. Compute the Frobenius distance squared from `maximallyMixed m d`:
   ```
   ∑ x, ∑ y, ‖ρ x y - maximallyMixed m d x y‖^2
     = (∑ x, ∑ y, ‖ρ x y‖^2) - 2 * N⁻¹ * (∑ x, (ρ x x).re) + N * (N⁻¹)^2
     = Purity(ρ) - N⁻¹.
   ```
3. Since every summand `‖ρ x y - maximallyMixed m d x y‖^2 ≥ 0`:
   - `N⁻¹ ≤ Purity(ρ)`;
   - If `Purity(ρ) ≤ N⁻¹`, then the nonnegative sum is `≤ 0`, hence every term is `0`,
     forcing `ρ x y = maximallyMixed m d x y` for all `x, y`, i.e.,
     `HasMaximallyMixedFirstReduction m hm ψ`!
-/

namespace SovereignBridge.AME113_R1_H2

open scoped BigOperators
open OpenQuantumProblem35

/-- Verbatim statement of `OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H2`. -/
def TargetH2 : Prop :=
  ∀ (n d m : ℕ), 1 ≤ d → ∀ (hm : m ≤ n) (ψ : StateVector n d),
    IsNormalized ψ →
    ((d ^ m : ℝ)⁻¹ ≤
      ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2) ∧
    ((∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2 ≤ (d ^ m : ℝ)⁻¹) →
      HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ)

/-- Splitting bijection `Config m d × Config (n - m) d ≃ Config n d` via `combineFirst`. -/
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
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Diagonal entries of `reducedDensityFirst` are real nonnegative sums of squared norms. -/
private lemma reducedDensityFirst_diag_ofReal {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d) (x : Config m d) :
    reducedDensityFirst (n := n) (d := d) m hm ψ x x =
      ((∑ z : Config (n - m) d, ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2 : ℝ) : ℂ) := by
  unfold reducedDensityFirst
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa [RCLike.star_def] using
    (RCLike.mul_conj (ψ (combineFirst (n := n) (d := d) m hm x z)))

/-- Trace of the reduced density matrix of a normalized state equals `1`. -/
private lemma reducedDensityFirst_trace_re {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d) (hnorm : IsNormalized ψ) :
    ∑ x : Config m d, (reducedDensityFirst (n := n) (d := d) m hm ψ x x).re = 1 := by
  have hsq : ∑ cfg : Config n d, ‖ψ cfg‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact (isNormalized_iff_norm_sq_eq_one ψ).mp hnorm
  have h1 :
      ∑ x : Config m d, (reducedDensityFirst (n := n) (d := d) m hm ψ x x).re =
      ∑ x : Config m d, ∑ z : Config (n - m) d,
        ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [reducedDensityFirst_diag_ofReal, Complex.ofReal_re]
  have hprod :
      ∑ x : Config m d, ∑ z : Config (n - m) d,
        ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2 =
      ∑ p : Config m d × Config (n - m) d, ‖ψ (combineFirstEquiv hm p)‖ ^ 2 :=
    (Fintype.sum_prod_type (fun p : Config m d × Config (n - m) d =>
      ‖ψ (combineFirstEquiv hm p)‖ ^ 2)).symm
  rw [h1, hprod]
  have h2 :
      ∑ p : Config m d × Config (n - m) d, ‖ψ (combineFirstEquiv hm p)‖ ^ 2 =
      ∑ cfg : Config n d, ‖ψ cfg‖ ^ 2 :=
    Fintype.sum_equiv (combineFirstEquiv hm) _ _ (fun _ => rfl)
  exact h2.trans hsq

/-- **Exact Frobenius-Distance / Scott Purity Identity:**
`∑ x y, ‖ρ x y - maximallyMixed m d x y‖^2 = Purity(ρ) - (d^m)⁻¹`. -/
private lemma frobenius_dist_sq_eq_purity_sub {n d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ n)
    (ψ : StateVector n d) (hnorm : IsNormalized ψ) :
    ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - maximallyMixed m d x y‖ ^ 2 =
      (∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2) - ((d ^ m : ℝ)⁻¹) := by
  let ρ := reducedDensityFirst (n := n) (d := d) m hm ψ
  let c : ℝ := (d ^ m : ℝ)⁻¹
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_ne : (d ^ m : ℝ) ≠ 0 := pow_ne_zero m (ne_of_gt hd_pos)
  have hdiag_norm : ∀ x : Config m d,
      ‖ρ x x - maximallyMixed m d x x‖ ^ 2 =
        ‖ρ x x‖ ^ 2 - 2 * c * (ρ x x).re + c ^ 2 := by
    intro x
    let r : ℝ := ∑ z : Config (n - m) d, ‖ψ (combineFirst m hm x z)‖ ^ 2
    have hreal : ρ x x = (r : ℂ) := by
      simpa [ρ, r] using reducedDensityFirst_diag_ofReal hm ψ x
    have hmm : maximallyMixed m d x x = (c : ℂ) := by
      simp [maximallyMixed_apply, c]
    rw [hreal, hmm, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hinner : ∀ x : Config m d,
      ∑ y : Config m d, ‖ρ x y - maximallyMixed m d x y‖ ^ 2 =
        (∑ y : Config m d, ‖ρ x y‖ ^ 2) + (c ^ 2 - 2 * c * (ρ x x).re) := by
    intro x
    have hpt : ∀ y : Config m d,
        ‖ρ x y - maximallyMixed m d x y‖ ^ 2 =
          ‖ρ x y‖ ^ 2 + (if y = x then c ^ 2 - 2 * c * (ρ x x).re else 0) := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, hdiag_norm y]
        ring
      · have hxy : x ≠ y := Ne.symm hyx
        simp [hyx, hxy, maximallyMixed_apply]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have houter :
      ∑ x : Config m d, ∑ y : Config m d, ‖ρ x y - maximallyMixed m d x y‖ ^ 2 =
      (∑ x : Config m d, ∑ y : Config m d, ‖ρ x y‖ ^ 2) +
        (∑ _x : Config m d, c ^ 2) - 2 * c * (∑ x : Config m d, (ρ x x).re) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hsum_c2 : ∑ _x : Config m d, c ^ 2 = c := by
    rw [Finset.sum_const, Finset.card_univ, card_config, nsmul_eq_mul]
    dsimp only [c]
    have hcast : ((d ^ m : ℕ) : ℝ) = (d : ℝ) ^ m := by push_cast; rfl
    rw [hcast, sq, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  have htr : ∑ x : Config m d, (ρ x x).re = 1 := reducedDensityFirst_trace_re hm ψ hnorm
  rw [houter, hsum_c2, htr]
  ring

/-- **Main Theorem:** Discharges `OpenQuantumProblem35.ame_11_3_open.R1.H2` completely. -/
theorem proof_ame_11_3_open_R1_H2 : TargetH2 := by
  intro n d m hd hm ψ hnorm
  have hid := frobenius_dist_sq_eq_purity_sub hd hm ψ hnorm
  have hnn : 0 ≤ ∑ x : Config m d, ∑ y : Config m d,
      ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - maximallyMixed m d x y‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  constructor
  · linarith
  · intro hle
    have hzero : ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - maximallyMixed m d x y‖ ^ 2 = 0 :=
      le_antisymm (by linarith) hnn
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _)] at hzero
    rw [HasMaximallyMixedFirstReduction]
    ext x y
    have hrow := hzero x (Finset.mem_univ x)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => sq_nonneg _)] at hrow
    have hent := hrow y (Finset.mem_univ y)
    have hnorm0 : ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - maximallyMixed m d x y‖ = 0 :=
      sq_eq_zero_iff.mp hent
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

#print axioms proof_ame_11_3_open_R1_H2

end SovereignBridge.AME113_R1_H2
