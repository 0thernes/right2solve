import OMAStatements.S_mo_514052

-- Problem: A Laplacian interpretation of the Descartes quadratic form
-- Upstream: statements/mo-514052.lean (declaration OMA.S_mo_514052.main)
-- Source: https://mathoverflow.net/questions/514052
-- Literature: Descartes Circle Theorem (1643) & Lagarias-Mallows-Wilks (2002) inversive Gram factorization
--   W = Pᵀ * B * P with B² = I and B 3 3 = 0, giving kᵀ W⁻¹ k = e₃ᵀ B e₃ = 0 and M = L_{K₄} - 2I with M⁻¹ = (1/4) M.
-- Credit: @0thernes (Alexander Stephen Donahue)

open Matrix

private def Bmat : OMA.S_mo_514052.Mat :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0]]

private lemma Bmat_mul_self : Bmat * Bmat = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, Fin.sum_univ_four]

private noncomputable def Pmat (x y r : Fin 4 → ℝ) : OMA.S_mo_514052.Mat :=
  Matrix.of
    ![fun i => x i / r i,
      fun i => y i / r i,
      fun i => (r i ^ 2 - x i ^ 2 - y i ^ 2) / (2 * r i),
      fun i => (r i)⁻¹]

private lemma weight_eq_factor (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    OMA.S_mo_514052.weight x y r = (Pmat x y r)ᵀ * Bmat * Pmat x y r := by
  ext i j
  have hri : r i ≠ 0 := ne_of_gt (hr i)
  have hrj : r j ≠ 0 := ne_of_gt (hr j)
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  simp [OMA.S_mo_514052.weight, Pmat, Bmat, Fin.sum_univ_four]
  field_simp [hri, hrj]
  ring

private def e3 : Fin 4 → ℝ := ![0, 0, 0, 1]

private lemma curvature_eq_P_transpose_e3 (x y r : Fin 4 → ℝ) :
    OMA.S_mo_514052.curvature r = (Pmat x y r)ᵀ *ᵥ e3 := by
  ext i
  simp [OMA.S_mo_514052.curvature, Pmat, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma e3_Bmat_e3 : dotProduct e3 (Bmat *ᵥ e3) = 0 := by
  simp [e3, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma part1 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hdet : (OMA.S_mo_514052.weight x y r).det ≠ 0) :
    dotProduct (OMA.S_mo_514052.curvature r)
      ((OMA.S_mo_514052.degree (OMA.S_mo_514052.weight x y r) -
        OMA.S_mo_514052.laplacian (OMA.S_mo_514052.weight x y r))⁻¹ *ᵥ
        OMA.S_mo_514052.curvature r) = 0 := by
  have hdeg : OMA.S_mo_514052.degree (OMA.S_mo_514052.weight x y r) -
      OMA.S_mo_514052.laplacian (OMA.S_mo_514052.weight x y r) =
      OMA.S_mo_514052.weight x y r := sub_sub_cancel _ _
  rw [hdeg]
  set P := Pmat x y r
  have hW : OMA.S_mo_514052.weight x y r = Pᵀ * Bmat * P := weight_eq_factor x y r hr
  have hPdet : P.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hW, Matrix.det_mul, Matrix.det_mul, h0, mul_zero]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPtunit : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hPunit
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPunit
  have hPtPt : Pᵀ * (Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Pᵀ hPtunit
  have hPtPt' : (Pᵀ)⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul Pᵀ hPtunit
  have hWinv : (OMA.S_mo_514052.weight x y r)⁻¹ = P⁻¹ * Bmat * (Pᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hW]
    calc (Pᵀ * Bmat * P) * (P⁻¹ * Bmat * (Pᵀ)⁻¹)
        = Pᵀ * Bmat * (P * P⁻¹) * Bmat * (Pᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (Bmat * Bmat) * (Pᵀ)⁻¹ := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pᵀ * (Pᵀ)⁻¹ := by rw [Bmat_mul_self, Matrix.mul_one]
      _ = 1 := hPtPt
  rw [hWinv, curvature_eq_P_transpose_e3 x y r]
  have hmv : (P⁻¹ * Bmat * (Pᵀ)⁻¹) *ᵥ (Pᵀ *ᵥ e3) = P⁻¹ *ᵥ (Bmat *ᵥ e3) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hPtPt', Matrix.mul_one]
  rw [hmv]
  have hmv2 : P *ᵥ (P⁻¹ *ᵥ (Bmat *ᵥ e3)) = Bmat *ᵥ e3 := by
    rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  calc dotProduct (Pᵀ *ᵥ e3) (P⁻¹ *ᵥ (Bmat *ᵥ e3))
      = dotProduct e3 (P *ᵥ (P⁻¹ *ᵥ (Bmat *ᵥ e3))) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    _ = dotProduct e3 (Bmat *ᵥ e3) := by rw [hmv2]
    _ = 0 := e3_Bmat_e3

private lemma Mmat_mul_quarter :
    (OMA.S_mo_514052.completeLaplacian - (2 : ℝ) • (1 : OMA.S_mo_514052.Mat)) *
      ((1 / 4 : ℝ) • (OMA.S_mo_514052.completeLaplacian - (2 : ℝ) • (1 : OMA.S_mo_514052.Mat))) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_514052.completeLaplacian, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  dsimp only
  refine ⟨part1 x y r hr, ?_⟩
  intro htan
  set M := OMA.S_mo_514052.completeLaplacian - (2 : ℝ) • (1 : OMA.S_mo_514052.Mat)
  have hWM : OMA.S_mo_514052.weight x y r = M := by
    ext i j
    have hri : r i ≠ 0 := ne_of_gt (hr i)
    have hrj : r j ≠ 0 := ne_of_gt (hr j)
    by_cases hij : i = j
    · subst hij
      simp only [OMA.S_mo_514052.weight, M, OMA.S_mo_514052.completeLaplacian,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, ite_true, smul_eq_mul]
      field_simp [hri]
      ring
    · simp only [OMA.S_mo_514052.weight, M, OMA.S_mo_514052.completeLaplacian,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, hij, ite_false, smul_eq_mul]
      rw [htan i j hij]
      field_simp [hri, hrj]
      ring
  have hMdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M * ((1 / 4 : ℝ) • M)).det = (1 : OMA.S_mo_514052.Mat).det :=
      congrArg Matrix.det Mmat_mul_quarter
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hMinv : M⁻¹ = (1 / 4 : ℝ) • M := Matrix.inv_eq_right_inv Mmat_mul_quarter
  have h0 := part1 x y r hr (by rwa [hWM])
  have hdeg : OMA.S_mo_514052.degree (OMA.S_mo_514052.weight x y r) -
      OMA.S_mo_514052.laplacian (OMA.S_mo_514052.weight x y r) =
      OMA.S_mo_514052.weight x y r := sub_sub_cancel _ _
  rw [hdeg, hWM, hMinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  linarith
