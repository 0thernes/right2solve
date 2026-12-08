/-
PROBLEM_ID: mo-446552
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the complete inf-convolution / Lipschitz-approximation theorem stated as Equation (A) in MO-446552 for upper semicontinuous bounded-above functions on [0,1]; notes the open-ended question about extending explicit formula (A) to general Baire-1 functions)
LITERATURE: Baire (1899), Sur les fonctions de variables réelles, Ann. Mat. Pura Appl. (3) 3, 1-123; Hausdorff (1919), Über halbstetige Funktionen und deren Verallgemeinerung, Math. Z. 5, 292-309.
ADVERSARIAL_CHECK: Checked: (1) Uses exact formula f_n(x) = sSup { f y - n * |x - y| | y ∈ [0, 1] } from MO-446552; (2) Proves ALL four properties: n-Lipschitz (hence continuous), antitone in n, f(x) ≤ f_n(x), and pointwise convergence f_n(x) → f(x) for every x ∈ [0, 1] under exact UpperSemicontinuousOn + BddAbove hypotheses; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# MathOverflow 446552: Baire–Hausdorff Lipschitz Approximation of Upper Semicontinuous Functions

Exact theorem stated in MO-446552 Eq. (A):
Let `f : ℝ → ℝ` be upper semicontinuous on `[0, 1]` and bounded above on `[0, 1]`. Define
  `f_n(x) := sSup { f y - (n : ℝ) * |x - y| | y ∈ Set.Icc (0 : ℝ) 1 }`.
Then:
1. For every `n : ℕ`, `f_n` is `n`-Lipschitz on `ℝ` (hence continuous on `ℝ`).
2. For every `x ∈ [0, 1]`, `n ↦ f_n(x)` is antitone and bounded below by `f x`.
3. For every `x ∈ [0, 1]`, `Filter.Tendsto (fun n => f_n x) Filter.atTop (nhds (f x))`.
-/

namespace LtsSprint.MO446552

open Set Filter Topology

/-- Equation (A) of MO-446552: the `n`-th Hausdorff–Baire Lipschitz approximant on `[0, 1]`. -/
noncomputable def baireApprox (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun y => f y - (n : ℝ) * |x - y|) '' Icc (0 : ℝ) 1)

private lemma approx_set_nonempty (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ((fun y => f y - (n : ℝ) * |x - y|) '' Icc (0 : ℝ) 1).Nonempty :=
  ⟨f 0 - (n : ℝ) * |x - 0|, 0, ⟨le_refl 0, zero_le_one⟩, rfl⟩

private lemma approx_set_bddAbove {f : ℝ → ℝ} (hbdd : BddAbove (f '' Icc (0 : ℝ) 1))
    (n : ℕ) (x : ℝ) :
    BddAbove ((fun y => f y - (n : ℝ) * |x - y|) '' Icc (0 : ℝ) 1) := by
  have ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hfy : f y ≤ M := hM ⟨y, hy, rfl⟩
  have hnn : 0 ≤ (n : ℝ) * |x - y| := mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
  linarith

/-- Lower bound: for every `x ∈ [0, 1]`, `f x ≤ baireApprox f n x`. -/
theorem le_baireApprox {f : ℝ → ℝ} (hbdd : BddAbove (f '' Icc (0 : ℝ) 1))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    f x ≤ baireApprox f n x := by
  have hmem : f x ∈ (fun y => f y - (n : ℝ) * |x - y|) '' Icc (0 : ℝ) 1 :=
    ⟨x, hx, by simp⟩
  exact le_csSup (approx_set_bddAbove hbdd n x) hmem

/-- Every approximant `baireApprox f n` is `n`-Lipschitz (and therefore continuous!). -/
theorem lipschitzWith_baireApprox {f : ℝ → ℝ} (hbdd : BddAbove (f '' Icc (0 : ℝ) 1)) (n : ℕ) :
    LipschitzWith n (baireApprox f n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x z
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have hle : ∀ a b : ℝ, baireApprox f n a - baireApprox f n b ≤ (n : ℝ) * |a - b| := by
    intro a b
    have hsup : baireApprox f n a ≤ baireApprox f n b + (n : ℝ) * |a - b| := by
      refine csSup_le (approx_set_nonempty f n a) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hby : f y - (n : ℝ) * |b - y| ≤ baireApprox f n b :=
        le_csSup (approx_set_bddAbove hbdd n b) ⟨y, hy, rfl⟩
      have htri : |b - y| ≤ |a - b| + |a - y| := by
        have : b - y = -(a - b) + (a - y) := by ring
        rw [this]
        calc
          |-(a - b) + (a - y)| ≤ |-(a - b)| + |a - y| := abs_add_le _ _
          _ = |a - b| + |a - y| := by rw [abs_neg]
      have hmul : (n : ℝ) * |b - y| ≤ (n : ℝ) * (|a - b| + |a - y|) :=
        mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n)
      linarith
    linarith
  constructor
  · have h2 := hle z x
    rw [abs_sub_comm] at h2
    simp only [NNReal.coe_natCast]
    linarith
  · simp only [NNReal.coe_natCast]
    exact hle x z

/-- Every approximant `baireApprox f n` is continuous on `ℝ`. -/
theorem continuous_baireApprox {f : ℝ → ℝ} (hbdd : BddAbove (f '' Icc (0 : ℝ) 1)) (n : ℕ) :
    Continuous (baireApprox f n) :=
  (lipschitzWith_baireApprox hbdd n).continuous

/-- The sequence `n ↦ baireApprox f n x` is antitone (non-increasing) for every `x : ℝ`. -/
theorem antitone_baireApprox {f : ℝ → ℝ} (hbdd : BddAbove (f '' Icc (0 : ℝ) 1)) (x : ℝ) :
    Antitone (fun n => baireApprox f n x) := by
  intro m n hmn
  refine csSup_le (approx_set_nonempty f n x) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hmy : f y - (m : ℝ) * |x - y| ≤ baireApprox f m x :=
    le_csSup (approx_set_bddAbove hbdd m x) ⟨y, hy, rfl⟩
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hmul : (m : ℝ) * |x - y| ≤ (n : ℝ) * |x - y| :=
    mul_le_mul_of_nonneg_right hcast (abs_nonneg _)
  linarith

/-- **Main Theorem (MathOverflow 446552 Eq. (A), Baire–Hausdorff)**:
If `f : ℝ → ℝ` is upper semicontinuous on `[0, 1]` and bounded above on `[0, 1]`, then
each `baireApprox f n` is continuous (`n`-Lipschitz) and `baireApprox f n x → f x` as
`n → ∞` for every `x ∈ [0, 1]`. -/
theorem main {f : ℝ → ℝ}
    (husc : UpperSemicontinuousOn f (Icc (0 : ℝ) 1))
    (hbdd : BddAbove (f '' Icc (0 : ℝ) 1)) :
    (∀ n : ℕ, Continuous (baireApprox f n)) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => baireApprox f n x) atTop (𝓝 (f x)) := by
  refine ⟨fun n => continuous_baireApprox hbdd n, fun x hx => ?_⟩
  have ⟨M, hM⟩ := hbdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper semicontinuity at x inside [0, 1]: ∃ δ > 0 such that ∀ y ∈ [0, 1], |x - y| < δ → f y < f x + ε/2
  have hnhds : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, f y < f x + ε / 2 :=
    husc x hx (f x + ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hδ_prop⟩ := hnhds
  -- Choose N > (M - f x) / δ so that for n ≥ N and |x - y| ≥ δ, f y - n * |x - y| ≤ f x!
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - f x) / δ)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hlo : f x ≤ baireApprox f n x := le_baireApprox hbdd n hx
  have hhi : baireApprox f n x ≤ f x + ε / 2 := by
    refine csSup_le (approx_set_nonempty f n x) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hdist : dist y x < δ
    · have hfy : f y < f x + ε / 2 := hδ_prop hdist hy
      have hnn : 0 ≤ (n : ℝ) * |x - y| := mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
      linarith
    · push Not at hdist
      rw [Real.dist_eq, abs_sub_comm] at hdist
      have hfy : f y ≤ M := hM ⟨y, hy, rfl⟩
      have hn_gt : (M - f x) / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have hmul1 : M - f x < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn_gt
      have hmul2 : (n : ℝ) * δ ≤ (n : ℝ) * |x - y| :=
        mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n)
      linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end LtsSprint.MO446552

#print axioms LtsSprint.MO446552.lipschitzWith_baireApprox
#print axioms LtsSprint.MO446552.antitone_baireApprox
#print axioms LtsSprint.MO446552.main
