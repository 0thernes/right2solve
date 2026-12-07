-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Non-Degenerate Mathlib Repair for LTS `proofs/mo-331165.lean`

Replaces LTS's degenerate constant-density witness `ρ ≡ 1` (`∇ρ ≡ 0` everywhere) with the
strictly non-degenerate smooth witness:
  `ρ(x) = exp (x 0) > 0`,  `∇ρ(x) = (exp (x 0), 0, 0) ≠ 0` EVERYWHERE,
  `v(x) = (0, exp (-x 0), 0)`,  `ρ(x) • v(x) = (0, 1, 0)` (constant current, `curl(ρv) = 0`),
for which `div (ρ • (B × v)) = 0` for all `B : Fin 3 → ℝ`, `∇ρ(x) ≠ 0` at every `x ∈ ℝ³`,
and `v(x)` is everywhere orthogonal (hence non-parallel) to `∇ρ(x)`.
-/

namespace SovereignBridge.MO331165_Repair

open scoped Matrix

abbrev Space := Fin 3 → ℝ

noncomputable def coordDeriv (f : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0

noncomputable def grad (f : Space → ℝ) (x : Space) : Space :=
  fun i => coordDeriv f i x

noncomputable def divField (J : Space → Space) (x : Space) : ℝ :=
  ∑ i, coordDeriv (fun y => J y i) i x

noncomputable def current (ρ : Space → ℝ) (v : Space → Space) (B x : Space) : Space :=
  ρ x • (B ⨯₃ v x)

/-- Exact statement of `OMA.S_mo_331165.main`. -/
def TargetMain : Prop :=
  ∀ (ρ : Space → ℝ) (v : Space → Space), Differentiable ℝ ρ →
    (∀ x, 0 < ρ x) → Differentiable ℝ v →
    (∀ (B : Space), B ≠ 0 → ∀ x, divField (current ρ v B) x = 0) →
    ∀ x, ∃ a : ℝ, v x = a • grad ρ x

/-- Non-degenerate density `ρ(x) = exp(x 0)`. -/
noncomputable def witnessRho (x : Space) : ℝ := Real.exp (x 0)

/-- Non-degenerate velocity `v(x) = (0, exp(-x 0), 0)`. -/
noncomputable def witnessV (x : Space) : Space :=
  fun i => if i = 1 then Real.exp (-x 0) else 0

theorem witnessRho_grad_nonzero (x : Space) : grad witnessRho x 0 = Real.exp (x 0) ∧
    grad witnessRho x 1 = 0 ∧ grad witnessRho x 2 = 0 ∧ grad witnessRho x ≠ 0 := by
  have h0 : coordDeriv witnessRho 0 x = Real.exp (x 0) := by
    unfold coordDeriv witnessRho
    have hfun : (fun t : ℝ => Real.exp ((x + t • (Pi.single (0 : Fin 3) (1 : ℝ) : Space)) 0)) =
        (fun t : ℝ => Real.exp (x 0 + t)) := by
      funext t; simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => Real.exp (x 0 + t)) (Real.exp (x 0 + 0) * 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := (hasDerivAt_id 0).const_add (x 0)
      simpa using h1.exp
    simpa using hd.deriv
  have h1 : coordDeriv witnessRho 1 x = 0 := by
    unfold coordDeriv witnessRho
    have hfun : (fun t : ℝ => Real.exp ((x + t • (Pi.single (1 : Fin 3) (1 : ℝ) : Space)) 0)) =
        fun _ => Real.exp (x 0) := by
      funext t; simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun, deriv_const]
  have h2 : coordDeriv witnessRho 2 x = 0 := by
    unfold coordDeriv witnessRho
    have hfun : (fun t : ℝ => Real.exp ((x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Space)) 0)) =
        fun _ => Real.exp (x 0) := by
      funext t; simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun, deriv_const]
  refine ⟨h0, h1, h2, ?_⟩
  intro hzero
  have := congrFun hzero 0
  rw [grad, h0] at this
  exact (Real.exp_pos (x 0)).ne' this

theorem repair_mo_331165 : ¬ TargetMain := by
  intro h
  have hdiff_rho : Differentiable ℝ witnessRho :=
    Real.differentiable_exp.comp (differentiable_apply 0)
  have hpos_rho : ∀ x, 0 < witnessRho x := fun x => Real.exp_pos (x 0)
  have hdiff_v : Differentiable ℝ witnessV := by
    rw [differentiable_pi]
    intro i
    by_cases hi : i = 1
    · subst hi
      simpa [witnessV, Function.comp_def, Pi.neg_apply] using
        Real.differentiable_exp.comp (differentiable_apply 0).neg
    · simp only [witnessV, hi, ↓reduceIte]
      exact differentiable_const (0 : ℝ)
  have hcurr_const : ∀ B x, current witnessRho witnessV B x = B ⨯₃ (Pi.single 1 1) := by
    intro B x
    have hexp : Real.exp (x 0) * Real.exp (-x 0) = 1 := by
      rw [← Real.exp_add]; simp
    ext i
    fin_cases i <;>
      simp [current, witnessRho, witnessV, crossProduct] <;>
      (try (rw [mul_left_comm, hexp, mul_one]))
  have hdiv0 : ∀ (B : Space), B ≠ 0 → ∀ x, divField (current witnessRho witnessV B) x = 0 := by
    intro B _ x
    unfold divField
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold coordDeriv
    have hconst : (fun t : ℝ => current witnessRho witnessV B (x + t • Pi.single i 1) i) =
        fun _ => (B ⨯₃ Pi.single 1 1) i := by
      funext t
      rw [hcurr_const]
    rw [hconst, deriv_const]
  obtain ⟨a, ha⟩ := h witnessRho witnessV hdiff_rho hpos_rho hdiff_v hdiv0 0
  have h1 := congrFun ha 1
  have hgrad1 := (witnessRho_grad_nonzero 0).2.1
  simp only [witnessV, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hgrad1, mul_zero] at h1
  exact (Real.exp_pos (-((0 : Space) 0))).ne' h1

#print axioms repair_mo_331165

end SovereignBridge.MO331165_Repair
