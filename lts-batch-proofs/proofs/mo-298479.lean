import OMAStatements.S_mo_298479

-- Problem: Control the variance of some coincidence statistic (Paninski Lemma 2)
-- Upstream: statements/mo-298479.lean (declaration OMA.S_mo_298479.main)
-- Source: https://mathoverflow.net/questions/298479
-- Literature: Clément L. Canonne, A Survey on Distribution Testing (FnT TCS 2020, Ch. 2 end remark)
--   refuting the printed equality in Paninski (2008), Lemma 2, via d = 2 equiprobable bins and m = 2 samples
--   (LHS = 2 != 1/2 = RHS).
-- Credit: @0thernes (Alexander Stephen Donahue)

private def equivFin2Fun : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl

private def equivFin1Fun : Fin 2 ≃ (Fin 1 → Fin 2) where
  toFun a := ![a]
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl

private lemma sum_fin2_fun (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ x : Fin 2 → Fin 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← Equiv.sum_comp equivFin2Fun, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) = _
  ring

private lemma sum_fin1_fun (f : (Fin 1 → Fin 2) → ℝ) :
    (∑ y : Fin 1 → Fin 2, f y) = f ![0] + f ![1] := by
  rw [← Equiv.sum_comp equivFin1Fun]
  simp only [Fin.sum_univ_two]
  rfl

private lemma upd0 (a b c : Fin 2) : Function.update (![a, b] : Fin 2 → Fin 2) 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma upd1 (a b c : Fin 2) : Function.update (![a, b] : Fin 2 → Fin 2) 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

private lemma k1_00 : OMA.S_mo_298479.K1 (![0, 0] : Fin 2 → Fin 2) = 0 := by decide
private lemma k1_01 : OMA.S_mo_298479.K1 (![0, 1] : Fin 2 → Fin 2) = 2 := by decide
private lemma k1_10 : OMA.S_mo_298479.K1 (![1, 0] : Fin 2 → Fin 2) = 2 := by decide
private lemma k1_11 : OMA.S_mo_298479.K1 (![1, 1] : Fin 2 → Fin 2) = 0 := by decide

private lemma b1_0_0 : OMA.S_mo_298479.B (![0] : Fin 1 → Fin 2) 0 = 1 := by decide
private lemma b1_0_1 : OMA.S_mo_298479.B (![0] : Fin 1 → Fin 2) 1 = 0 := by decide
private lemma b1_1_0 : OMA.S_mo_298479.B (![1] : Fin 1 → Fin 2) 0 = 0 := by decide
private lemma b1_1_1 : OMA.S_mo_298479.B (![1] : Fin 1 → Fin 2) 1 = 1 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro h
  have hspec := h 2 2 (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num)
    (by simp [Fin.sum_univ_two])
    (by decide)
  have h1 :
      (1 / 2 : ℝ) * OMA.S_mo_298479.expect 2 (fun _ => (1 / 2 : ℝ))
        (fun x => OMA.S_mo_298479.expect 2 (fun _ => (1 / 2 : ℝ))
          (fun x' => ∑ j : Fin 2, ((OMA.S_mo_298479.K1 x : ℝ) -
            (OMA.S_mo_298479.K1 (Function.update x j (x' j)) : ℝ)) ^ 2)) =
      ((2 : ℝ) / 2) * OMA.S_mo_298479.expect 1 (fun _ => (1 / 2 : ℝ))
        (fun y => ∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          ((if OMA.S_mo_298479.B y i = 0 ∧ 0 < OMA.S_mo_298479.B y j then (1 : ℝ) else 0) +
            (if OMA.S_mo_298479.B y j = 0 ∧ 0 < OMA.S_mo_298479.B y i then (1 : ℝ) else 0))) := hspec
  dsimp only [OMA.S_mo_298479.expect] at h1
  simp only [sum_fin2_fun, sum_fin1_fun, Fin.prod_univ_two, Fin.prod_univ_one,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    upd0, upd1, k1_00, k1_01, k1_10, k1_11, b1_0_0, b1_0_1, b1_1_0, b1_1_1] at h1
  norm_num at h1
