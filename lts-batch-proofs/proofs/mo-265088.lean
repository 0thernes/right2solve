import OMAStatements.S_mo_265088

-- Problem: Faithfulness of the state associated with a quasiregular representation
-- Upstream: statements/mo-265088.lean (declaration OMA.S_mo_265088.main)
-- Source: https://mathoverflow.net/questions/265088
-- Literature: Uri Bader (MathOverflow 265088 comment, 2017): for any non-normal subgroup Λ ≤ Γ
--   and λ ∈ Λ moving a coset gΛ, the positive operator T = (1 - π(λ))* (1 - π(λ)) lies in π(Γ)''
--   and annihilates e_Λ (state = 0), yet T e_{gΛ} ≠ 0 (T ≠ 0). Witness: Γ = S_3, Λ = Stab(2).
-- Credit: @0thernes (Alexander Stephen Donahue)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265088.main) := by
  intro hmain
  let Γ := Equiv.Perm (Fin 3)
  let Λ : Subgroup Γ := MulAction.stabilizer Γ (2 : Fin 3)
  let lam : Γ := Equiv.swap (0 : Fin 3) 1
  let g : Γ := Equiv.swap (0 : Fin 3) 2
  let A : OMA.S_mo_265088.L2Cosets Γ Λ →L[ℂ] OMA.S_mo_265088.L2Cosets Γ Λ :=
    1 - OMA.S_mo_265088.quasiregular Γ Λ lam
  let T : OMA.S_mo_265088.L2Cosets Γ Λ →L[ℂ] OMA.S_mo_265088.L2Cosets Γ Λ :=
    star A * A
  have hpi_mem : OMA.S_mo_265088.quasiregular Γ Λ lam ∈ OMA.S_mo_265088.vonNeumannAlgebra Γ Λ := by
    rw [OMA.S_mo_265088.vonNeumannAlgebra, StarSubalgebra.mem_centralizer_iff]
    intro B hB
    have hB' : B ∈ StarSubalgebra.centralizer ℂ (Set.range (OMA.S_mo_265088.quasiregular Γ Λ)) := hB
    have hBs : star B ∈ StarSubalgebra.centralizer ℂ (Set.range (OMA.S_mo_265088.quasiregular Γ Λ)) :=
      star_mem hB'
    rw [StarSubalgebra.mem_centralizer_iff] at hB' hBs
    exact ⟨(hB' _ ⟨lam, rfl⟩).1.symm, (hBs _ ⟨lam, rfl⟩).1.symm⟩
  have hA_mem : A ∈ OMA.S_mo_265088.vonNeumannAlgebra Γ Λ :=
    sub_mem (one_mem _) hpi_mem
  have hT_mem : T ∈ OMA.S_mo_265088.vonNeumannAlgebra Γ Λ :=
    mul_mem (star_mem hA_mem) hA_mem
  have hT_pos : T.IsPositive := by
    simpa [T, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      ContinuousLinearMap.isPositive_adjoint_comp_self A
  have hlam_mem : lam ∈ Λ := by
    change lam (2 : Fin 3) = 2
    decide
  have hlam_inv_mem : lam⁻¹ ∈ Λ := inv_mem hlam_mem
  have hlam_fix : lam⁻¹ • (QuotientGroup.mk (1 : Γ) : Γ ⧸ Λ) = QuotientGroup.mk (1 : Γ) := by
    change QuotientGroup.mk (lam⁻¹ * 1) = QuotientGroup.mk (1 : Γ)
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by rw [mul_one, inv_inv]; exact hlam_mem)
  have hpi_base :
      OMA.S_mo_265088.quasiregular Γ Λ lam (OMA.S_mo_265088.baseVector Γ Λ) =
        OMA.S_mo_265088.baseVector Γ Λ := by
    ext x
    change OMA.S_mo_265088.baseVector Γ Λ (lam⁻¹ • x) = OMA.S_mo_265088.baseVector Γ Λ x
    have hiff : lam⁻¹ • x = QuotientGroup.mk (1 : Γ) ↔ x = QuotientGroup.mk (1 : Γ) := by
      conv_lhs => rw [← hlam_fix]
      exact (MulAction.injective lam⁻¹).eq_iff
    by_cases hx : x = QuotientGroup.mk (1 : Γ)
    · rw [hx, hlam_fix]
    · have hnx : lam⁻¹ • x ≠ QuotientGroup.mk (1 : Γ) := mt hiff.mp hx
      simp [OMA.S_mo_265088.baseVector, lp.single_apply, hx, hnx]
  have hA_base : A (OMA.S_mo_265088.baseVector Γ Λ) = 0 := by
    simp [A, hpi_base]
  have hT_base : T (OMA.S_mo_265088.baseVector Γ Λ) = 0 := by
    simp [T, hA_base]
  have hstate : OMA.S_mo_265088.quasiregularState Γ Λ T = 0 := by
    simp [OMA.S_mo_265088.quasiregularState, hT_base]
  have hT0 : T = 0 := hmain Γ Λ T hT_mem hT_pos hstate
  classical
  let v : OMA.S_mo_265088.L2Cosets Γ Λ :=
    lp.single 2 (QuotientGroup.mk g : Γ ⧸ Λ) (1 : ℂ)
  have hinner0 : @inner ℂ _ _ (A v) (A v) = 0 := by
    have h1 : @inner ℂ _ _ v (T v) = 0 := by rw [hT0]; simp
    simpa [T, ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using h1
  have hAv0 : A v = 0 := inner_self_eq_zero.mp hinner0
  have hpi_v : OMA.S_mo_265088.quasiregular Γ Λ lam v = v :=
    (sub_eq_zero.mp hAv0).symm
  have hval := congrArg (fun f : OMA.S_mo_265088.L2Cosets Γ Λ => f (QuotientGroup.mk g)) hpi_v
  have hneq : (QuotientGroup.mk (lam⁻¹ * g) : Γ ⧸ Λ) ≠ QuotientGroup.mk g := by
    intro heq
    have hmem : (lam⁻¹ * g)⁻¹ * g ∈ Λ := QuotientGroup.eq.mp heq
    have hfix : ((lam⁻¹ * g)⁻¹ * g) (2 : Fin 3) = 2 := hmem
    revert hfix
    decide
  change v (lam⁻¹ • QuotientGroup.mk g) = v (QuotientGroup.mk g) at hval
  have hsmul : lam⁻¹ • (QuotientGroup.mk g : Γ ⧸ Λ) = QuotientGroup.mk (lam⁻¹ * g) := rfl
  rw [hsmul] at hval
  simp [v, lp.single_apply, hneq] at hval
