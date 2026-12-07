-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Proof of Unsolved LTS Reduction Step `OpenQuantumProblem35.ame_10_6_open.R1.H2`

Original independent proof of the **General Even-Party Perfect-Tensor Cut-Reduction and
Normalization Theorem** (Goyeneche et al., Phys. Rev. A 92, 032316, 2015, Prop. 1;
Helwig et al., Phys. Rev. A 86, 052335, 2012), discharging the currently unsolved
step `H2` of `OMA.R_OpenQuantumProblem35_ame_10_6_open_R1`.

Proof outline:
1. **Automatic Normalization:** Pick the canonical cut `S₀ = {0, ..., k - 1}` (which contains `0`
   since `1 ≤ k`). The matrix equation `A_{S₀} * A_{S₀}ᴴ = maximallyMixed k d` has diagonal trace
   `∑ x, ∑ z, ‖A_{S₀} x z‖^2 = ‖ψ‖^2` on the left and `∑ x, (d^k)⁻¹ = 1` on the right (`d ≥ 2`),
   yielding `‖ψ‖^2 = 1`, hence `IsNormalized ψ`.
2. **Complement-Cut Duality:** For any `k`-subset `S ⊆ Fin (2k)`:
   - If `0 ∈ S`, hypothesis gives `A_S * A_Sᴴ = maximallyMixed k d`.
   - If `0 ∉ S`, then `0 ∈ Sᶜ` with `Sᶜ.card = k`, so `A_{Sᶜ} * A_{Sᶜ}ᴴ = c • 1` with
     `c = (d^k : ℂ)⁻¹ ≠ 0`. Setting `B = c⁻¹ • A_{Sᶜ}ᴴ`, `A_{Sᶜ} * B = 1`, so by finite-dimensional
     square-matrix invertibility (`Matrix.mul_eq_one_comm`), `B * A_{Sᶜ} = 1`, i.e.,
     `A_{Sᶜ}ᴴ * A_{Sᶜ} = c • 1`. Since `A_S = (A_{Sᶜ})ᵀ`, taking transpose yields
     `(A_S * A_Sᴴ) x y = (A_{Sᶜ}ᴴ * A_{Sᶜ}) y x = (c • 1) y x = maximallyMixed k d x y`!
3. **Full Permutation Invariance:** For every `π : Equiv.Perm (Fin (2k))`, let
   `S = {t | (π t).1 < k}`. The bijection between `Config (2k) d` and `Config k d × Config k d`
   induced by `S` relates `reducedDensityFirst k _ (permuteState π ψ)` to `A_S * A_Sᴴ` by a
   within-block permutation `σL : Equiv.Perm (Fin k)`, preserving `maximallyMixed k d`!
-/

namespace SovereignBridge.AME106_R1_H2

open scoped BigOperators
open OpenQuantumProblem35

/-- Verbatim statement of `OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2`. -/
def TargetH2 : Prop :=
  ∀ (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (ψ : StateVector (2 * k) d),
    (∀ (S : Finset (Fin (2 * k))) (hS : S.card = k), (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      let hSc : Sᶜ.card = k := by
        have hc := Finset.card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      let A : Matrix (Config k d) (Config k d) ℂ := fun x z =>
        ψ (fun t =>
          if ht : t ∈ S then
            x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))
      A * A.conjTranspose = maximallyMixed k d) →
    IsAME (n := 2 * k) (d := d) ψ

private lemma card_compl_half {k : ℕ} (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    Sᶜ.card = k := by
  have hc := Finset.card_compl S
  simp only [Fintype.card_fin] at hc
  omega

/-- Canonical splitting equivalence `Config (2*k) d ≃ Config k d × Config k d` along any `k`-subset `S`. -/
private def splitEquiv {k d : ℕ} (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    Config k d × Config k d ≃ Config (2 * k) d where
  toFun p t :=
    if ht : t ∈ S then
      p.1 ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      p.2 ((Sᶜ.orderIsoOfFin (card_compl_half S hS)).symm ⟨t, by simpa using ht⟩)
  invFun cfg :=
    (fun i => cfg (S.orderIsoOfFin hS i).1,
     fun j => cfg (Sᶜ.orderIsoOfFin (card_compl_half S hS) j).1)
  left_inv p := Prod.ext
    (funext fun i => by
      have hm : (S.orderIsoOfFin hS i).1 ∈ S := (S.orderIsoOfFin hS i).2
      simp only [hm, dite_true]
      exact congrArg p.1 ((S.orderIsoOfFin hS).symm_apply_apply i))
    (funext fun i => by
      have hmc : (Sᶜ.orderIsoOfFin (card_compl_half S hS) i).1 ∈ Sᶜ :=
        (Sᶜ.orderIsoOfFin (card_compl_half S hS) i).2
      have hnm : (Sᶜ.orderIsoOfFin (card_compl_half S hS) i).1 ∉ S :=
        Finset.mem_compl.mp hmc
      simp only [hnm, dite_false]
      exact congrArg p.2 ((Sᶜ.orderIsoOfFin (card_compl_half S hS)).symm_apply_apply i))
  right_inv cfg := by
    funext t
    by_cases ht : t ∈ S
    · simp only [ht, dite_true]
      have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩
      exact congrArg cfg (congrArg Subtype.val h)
    · simp only [ht, dite_false]
      have h := (Sᶜ.orderIsoOfFin (card_compl_half S hS)).apply_symm_apply ⟨t, by simpa using ht⟩
      exact congrArg cfg (congrArg Subtype.val h)

private noncomputable def cutMatrix {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) : Matrix (Config k d) (Config k d) ℂ :=
  fun x z => ψ (splitEquiv S hS (x, z))

/-- Complementary cut matrix is the exact transpose: `cutMatrix ψ S hS x z = cutMatrix ψ Sᶜ hSc z x`. -/
private lemma cutMatrix_compl {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (x z : Config k d) :
    cutMatrix ψ S hS x z = cutMatrix ψ Sᶜ (card_compl_half S hS) z x := by
  unfold cutMatrix splitEquiv
  simp only [Equiv.coe_fn_mk]
  apply congrArg ψ
  funext t
  by_cases ht : t ∈ S
  · have hnc : t ∉ Sᶜ := by simpa using ht
    simp only [ht, hnc, ↓reduceDIte]
    apply congrArg x
    have htr : ∀ (T₁ T₂ : Finset (Fin (2 * k))) (h₁ : T₁.card = k) (h₂ : T₂.card = k),
        T₁ = T₂ → ∀ (ht₁ : t ∈ T₁) (ht₂ : t ∈ T₂),
        (T₁.orderIsoOfFin h₁).symm ⟨t, ht₁⟩ = (T₂.orderIsoOfFin h₂).symm ⟨t, ht₂⟩ := by
      intro T₁ T₂ h₁ h₂ heq ht₁ ht₂
      subst heq
      rfl
    exact htr S Sᶜᶜ hS (card_compl_half Sᶜ (card_compl_half S hS)) (compl_compl S).symm ht (by simpa using hnc)
  · have hc : t ∈ Sᶜ := by simpa using ht
    simp only [ht, hc, ↓reduceDIte]

/-- Finite-dimensional square-matrix right-to-left unitarity:
if `A * Aᴴ = c • 1` with `c ≠ 0`, then `Aᴴ * A = c • 1`. -/
private lemma conjTranspose_mul_self_of_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0) (h : A * A.conjTranspose = c • (1 : Matrix ι ι ℂ)) :
    A.conjTranspose * A = c • (1 : Matrix ι ι ℂ) := by
  have h1 : A * (c⁻¹ • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdet_mul : A.det * (c⁻¹ • A.conjTranspose).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul)
  have hinv_eq : c⁻¹ • A.conjTranspose = A⁻¹ := by
    calc c⁻¹ • A.conjTranspose
        = (A⁻¹ * A) * (c⁻¹ • A.conjTranspose) := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mul]
      _ = A⁻¹ * (A * (c⁻¹ • A.conjTranspose)) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [h1, Matrix.mul_one]
  have h2 : (c⁻¹ • A.conjTranspose) * A = 1 := by
    rw [hinv_eq, Matrix.nonsing_inv_mul A hunit]
  calc A.conjTranspose * A
      = c • ((c⁻¹ • A.conjTranspose) * A) := by
          rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • (1 : Matrix ι ι ℂ) := by rw [h2]

/-- Complementary cut preserves maximally mixed reduction. -/
private lemma cutMatrix_mul_conjTranspose_compl {k d : ℕ} (hd : 2 ≤ d)
    (ψ : StateVector (2 * k) d) (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (hSc_mm : cutMatrix ψ Sᶜ (card_compl_half S hS) *
        (cutMatrix ψ Sᶜ (card_compl_half S hS)).conjTranspose = maximallyMixed k d) :
    cutMatrix ψ S hS * (cutMatrix ψ S hS).conjTranspose = maximallyMixed k d := by
  let c : ℂ := ((Fintype.card (Config k d) : ℂ)⁻¹)
  have hcard_pos : 0 < Fintype.card (Config k d) := by
    rw [card_config]
    exact pow_pos (by omega : 0 < d) k
  have hcard_ne : (Fintype.card (Config k d) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard_pos)
  have hc : c ≠ 0 := inv_ne_zero hcard_ne
  have hleft : (cutMatrix ψ Sᶜ (card_compl_half S hS)).conjTranspose *
      cutMatrix ψ Sᶜ (card_compl_half S hS) = c • (1 : Matrix (Config k d) (Config k d) ℂ) :=
    conjTranspose_mul_self_of_mul_conjTranspose _ c hc hSc_mm
  ext x y
  have hEntry :
      (cutMatrix ψ S hS * (cutMatrix ψ S hS).conjTranspose) x y =
      ((cutMatrix ψ Sᶜ (card_compl_half S hS)).conjTranspose *
        cutMatrix ψ Sᶜ (card_compl_half S hS)) y x := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [cutMatrix_compl ψ S hS x z, cutMatrix_compl ψ S hS y z, mul_comm]
  rw [hEntry, hleft]
  simp only [maximallyMixed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, c]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx]

private lemma permuteConfig_bijective {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Bijective (permuteConfig (n := n) (d := d) π) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    funext i
    simpa [permuteConfig] using congrFun h (π.symm i)
  · intro y
    refine ⟨permuteConfig π.symm y, ?_⟩
    funext i
    simp [permuteConfig]

/-- **Main Theorem:** Discharges `OpenQuantumProblem35.ame_10_6_open.R1.H2` completely. -/
theorem proof_ame_10_6_open_R1_H2 : TargetH2 := by
  intro k d hk hd ψ hcuts
  -- Helper: cutMatrix A * Aᴴ = maximallyMixed k d for EVERY k-subset S (whether 0 ∈ S or 0 ∉ S!)
  have hall_cuts : ∀ (S : Finset (Fin (2 * k))) (hS : S.card = k),
      cutMatrix ψ S hS * (cutMatrix ψ S hS).conjTranspose = maximallyMixed k d := by
    intro S hS
    by_cases h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S
    · exact hcuts S hS h0
    · have h0c : (⟨0, by omega⟩ : Fin (2 * k)) ∈ Sᶜ := Finset.mem_compl.mpr h0
      have hSc_mm := hcuts Sᶜ (card_compl_half S hS) h0c
      exact cutMatrix_mul_conjTranspose_compl hd ψ S hS hSc_mm
  -- Step 1: Prove `IsNormalized ψ` by taking trace of any canonical cut S₀ = {t | t.1 < k}
  let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => t.1 < k)
  have hS₀_card : S₀.card = k := by
    have hbij : S₀.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
        simp [S₀, i.2]
    simpa using hbij
  have hnorm : IsNormalized ψ := by
    rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
    have htr_eq :
        ∑ x : Config k d, (cutMatrix ψ S₀ hS₀_card * (cutMatrix ψ S₀ hS₀_card).conjTranspose) x x =
        ∑ x : Config k d, maximallyMixed k d x x := by
      rw [hall_cuts S₀ hS₀_card]
    have hcard_pos : 0 < Fintype.card (Config k d) := by
      rw [card_config]; exact pow_pos (by omega : 0 < d) k
    have hcard_ne : (Fintype.card (Config k d) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard_pos)
    have hpow_ne : ((d : ℂ) ^ k) ≠ 0 := by
      rw [card_config] at hcard_ne
      simpa using hcard_ne
    have hrhs : ∑ x : Config k d, maximallyMixed k d x x = 1 := by
      simp [maximallyMixed_apply, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpow_ne]
    have hlhs :
        ∑ x : Config k d, (cutMatrix ψ S₀ hS₀_card * (cutMatrix ψ S₀ hS₀_card).conjTranspose) x x =
        ((∑ cfg : Config (2 * k) d, ‖ψ cfg‖ ^ 2 : ℝ) : ℂ) := by
      have h1 :
          ∑ x : Config k d, (cutMatrix ψ S₀ hS₀_card * (cutMatrix ψ S₀ hS₀_card).conjTranspose) x x =
          ∑ p : Config k d × Config k d,
            ((‖ψ (splitEquiv S₀ hS₀_card p)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix]
        refine Finset.sum_congr rfl fun z _ => ?_
        simpa [RCLike.star_def] using (RCLike.mul_conj (ψ (splitEquiv S₀ hS₀_card (x, z))))
      rw [h1, ← Complex.ofReal_sum]
      congr 1
      exact Fintype.sum_equiv (splitEquiv S₀ hS₀_card) _ _ (fun _ => rfl)
    rw [hlhs, hrhs] at htr_eq
    exact Complex.ofReal_injective (by simpa using htr_eq)
  -- Step 2: Prove `HasMaximallyMixedFirstReduction` for every `π : Equiv.Perm (Fin (2 * k))`
  refine ⟨hnorm, ?_⟩
  intro π
  have hdiv : (2 * k) / 2 = k := by omega
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => (π t).1 < k)
  have hS : S.card = k := by
    have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h
        exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
      · intro i _
        refine ⟨π.symm ⟨i.1, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp [S, i.2]
    simpa using hbij
  have hSc : Sᶜ.card = k := card_compl_half S hS
  -- Build within-block permutations σL : Fin k ≃ Fin k and σR : Fin k ≃ Fin k
  -- mapping canonical order on S (resp. Sᶜ) to π's left (resp. right) indices.
  have hge_c : ∀ t : Fin (2 * k), t ∈ Sᶜ → k ≤ (π t).1 := by
    intro t ht
    have hnt : t ∉ S := Finset.mem_compl.mp ht
    by_contra hlt
    push Not at hlt
    exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  let σL : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(π (S.orderIsoOfFin hS i).1).1,
        (Finset.mem_filter.mp (S.orderIsoOfFin hS i).2).2⟩
      invFun := fun i => (S.orderIsoOfFin hS).symm
        ⟨π.symm ⟨i.1, by omega⟩, by simp [S, i.2]⟩
      left_inv := fun i => by
        have harg : (⟨π.symm ⟨(π (S.orderIsoOfFin hS i).1).1, by omega⟩,
            by simp [S]⟩ : S) =
            S.orderIsoOfFin hS i := by
          apply Subtype.ext
          dsimp only
          have hfin : (⟨(π (S.orderIsoOfFin hS i).1).1, by omega⟩ : Fin (2 * k)) =
              π (S.orderIsoOfFin hS i).1 := Fin.ext rfl
          rw [hfin, π.symm_apply_apply]
        simp only [harg, (S.orderIsoOfFin hS).symm_apply_apply]
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨π.symm ⟨i.1, by omega⟩, by simp [S, i.2]⟩
        rw [congrArg Subtype.val h, π.apply_symm_apply] }
  let σR : Equiv.Perm (Fin k) :=
    { toFun := fun j => ⟨(π (Sᶜ.orderIsoOfFin hSc j).1).1 - k, by
        have hlt := (π (Sᶜ.orderIsoOfFin hSc j).1).2
        have hge := hge_c _ (Sᶜ.orderIsoOfFin hSc j).2
        omega⟩
      invFun := fun j => (Sᶜ.orderIsoOfFin hSc).symm
        ⟨π.symm ⟨k + j.1, by omega⟩, by
          rw [Finset.mem_compl]
          intro hm
          have hlt := (Finset.mem_filter.mp hm).2
          simp only [π.apply_symm_apply] at hlt
          omega⟩
      left_inv := fun j => by
        have hge := hge_c _ (Sᶜ.orderIsoOfFin hSc j).2
        have harg : (⟨π.symm ⟨k + ((π (Sᶜ.orderIsoOfFin hSc j).1).1 - k), by omega⟩, by
            rw [Finset.mem_compl]
            intro hm
            have hlt := (Finset.mem_filter.mp hm).2
            simp only [π.apply_symm_apply] at hlt
            omega⟩ : ↑(Sᶜ)) =
            Sᶜ.orderIsoOfFin hSc j := by
          apply Subtype.ext
          dsimp only
          have hfin : (⟨k + ((π (Sᶜ.orderIsoOfFin hSc j).1).1 - k), by omega⟩ : Fin (2 * k)) =
              π (Sᶜ.orderIsoOfFin hSc j).1 := by
            apply Fin.ext; dsimp only; omega
          rw [hfin, π.symm_apply_apply]
        dsimp only
        rw [harg, (Sᶜ.orderIsoOfFin hSc).symm_apply_apply]
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have h := (Sᶜ.orderIsoOfFin hSc).apply_symm_apply
          ⟨π.symm ⟨k + j.1, by omega⟩, by
            rw [Finset.mem_compl]; intro hm
            have hlt := (Finset.mem_filter.mp hm).2
            simp only [π.apply_symm_apply] at hlt; omega⟩
        rw [congrArg Subtype.val h, π.apply_symm_apply]
        dsimp only; omega }
  -- Now prove `HasMaximallyMixedFirstReduction (n := 2 * k) (2 * k / 2) _ (permuteState π ψ)`
  -- by rewriting `(2 * k) / 2` to `k`!
  have hgoal_k : HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) k (by omega)
      (permuteState π ψ) := by
    rw [HasMaximallyMixedFirstReduction]
    ext x y
    -- Show permuteConfig π (combineFirst k _ x z) = splitEquiv S hS (permuteConfig σL x, permuteConfig σR z')
    let zCast : Config (2 * k - k) d ≃ Config k d :=
      Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega : 2 * k - k = k))
    have hcfg : ∀ (w : Config k d) (z : Config (2 * k - k) d),
        permuteConfig π (combineFirst (n := 2 * k) (d := d) k (by omega) w z) =
        splitEquiv S hS (permuteConfig σL w, permuteConfig σR (zCast z)) := by
      intro w z
      funext t
      simp only [permuteConfig, combineFirst, splitEquiv, Equiv.coe_fn_mk]
      by_cases ht : t ∈ S
      · have hlt : (π t).1 < k := (Finset.mem_filter.mp ht).2
        simp only [ht, hlt, dite_true]
        congr 1
        apply Fin.ext
        dsimp only [σL, Equiv.coe_fn_mk]
        have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩
        rw [congrArg Subtype.val h]
      · have hge : ¬ (π t).1 < k := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [ht, hge, dite_false]
        have h := (Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨t, by simpa using ht⟩
        dsimp only [zCast, Equiv.piCongrLeft'_apply, σR, Equiv.coe_fn_mk]
        congr 1
        apply Fin.ext
        simp only [finCongr_symm, finCongr_apply, Fin.cast_mk]
        rw [congrArg Subtype.val h]
    have hred_eq :
        reducedDensityFirst (n := 2 * k) (d := d) k (by omega) (permuteState π ψ) x y =
        (cutMatrix ψ S hS * (cutMatrix ψ S hS).conjTranspose)
          (permuteConfig σL x) (permuteConfig σL y) := by
      simp only [reducedDensityFirst, permuteState_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, cutMatrix]
      have hterm : ∀ z : Config (2 * k - k) d,
          ψ (permuteConfig π (combineFirst (n := 2 * k) (d := d) k (by omega) x z)) *
            star (ψ (permuteConfig π (combineFirst (n := 2 * k) (d := d) k (by omega) y z))) =
          ψ (splitEquiv S hS (permuteConfig σL x, permuteConfig σR (zCast z))) *
            star (ψ (splitEquiv S hS (permuteConfig σL y, permuteConfig σR (zCast z)))) := by
        intro z
        rw [hcfg x z, hcfg y z]
      simp_rw [hterm]
      have hbij : Function.Bijective (fun z : Config (2 * k - k) d => permuteConfig σR (zCast z)) :=
        (permuteConfig_bijective σR).comp zCast.bijective
      exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
    rw [hred_eq, hall_cuts S hS, maximallyMixed_apply, maximallyMixed_apply]
    have hiff : permuteConfig σL x = permuteConfig σL y ↔ x = y :=
      (permuteConfig_bijective σL).1.eq_iff
    simp [hiff]
  -- Convert `k` back to `(2 * k) / 2` cleanly via `hdiv`
  have hcast_eq : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ 2 * k) (hm₂ : m₂ ≤ 2 * k) (heq : m₁ = m₂),
      HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) m₁ hm₁ (permuteState π ψ) →
      HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) m₂ hm₂ (permuteState π ψ) := by
    intro m₁ m₂ hm₁ hm₂ heq h
    subst heq
    exact h
  exact hcast_eq k ((2 * k) / 2) (by omega) (Nat.div_le_self (2 * k) 2) hdiv.symm hgoal_k

#print axioms proof_ame_10_6_open_R1_H2

end SovereignBridge.AME106_R1_H2
