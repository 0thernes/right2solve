-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Mathlib

/-!
# Non-Degenerate Mathlib Repair for LTS `proofs/mo-217457.lean`

Replaces LTS's post-review proof-golfed degenerate witness `(X, 0, 0)` (where the 2nd and 3rd
claims are identically zero, `b 0 = c 0 = 1`) with the strictly non-degenerate symmetric
joint distribution:
  `P(0, 0, 0) = 1/4`,  `P(1, 1, 1) = 3/4`,
for which EVERY marginal and total mass at `0` satisfies `a 0 = b 0 = c 0 = s 0 = 1/4 ∈ (0, 1)`,
and BOTH determinant monotonicity conjectures fail strictly:
  `D_1 = 16 > 10 = D_2`  AND  `D̃_0 = -7 < -1 = D̃_1`!
-/

namespace SovereignBridge.MO217457_Repair

abbrev Claims := ℕ × ℕ × ℕ

noncomputable def mass (p : PMF Claims) (f : Claims → ℕ) (k : ℕ) : ℝ :=
  ((p.map f) k).toReal

def total (v : Claims) : ℕ := v.1 + v.2.1 + v.2.2

noncomputable def seq (s force : ℕ → ℝ) (u₀ u₁ u₂ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | 1 => u₁
  | 2 => u₂
  | n + 3 => (seq s force u₀ u₁ u₂ n + force (n + 3) -
      ∑ k : Fin (n + 2), s (k.val + 1) * seq s force u₀ u₁ u₂ (n + 2 - k.val)) / s 0
termination_by n => n
decreasing_by all_goals omega

noncomputable def alpha (p : PMF Claims) : ℕ → ℝ :=
  let a := mass p (fun v => v.1)
  let b := mass p (fun v => v.2.1)
  let c := mass p (fun v => v.2.2)
  seq (mass p total) (fun n => -a (n - 2)) 1 0 (-1 / (b 0 * c 0))

noncomputable def beta (p : PMF Claims) : ℕ → ℝ :=
  let a := mass p (fun v => v.1)
  let b := mass p (fun v => v.2.1)
  let c := mass p (fun v => v.2.2)
  seq (mass p total)
    (fun n => -a (n - 2) * c 0 + c 0 * ∑ k ∈ Finset.range n, a k * b (n - 1 - k))
    0 1 (-(c 1) / (c 0) - 1 / (b 0))

noncomputable def detAt (p : PMF Claims) (h n : ℕ) : ℝ :=
  alpha p n * beta p (n + h) - beta p n * alpha p (n + h)

/-- Exact statement of `OMA.S_mo_217457.main`. -/
def TargetMain : Prop :=
  ∀ p : PMF Claims, 0 < mass p total 0 → mass p total 0 < 1 → ∀ n : ℕ,
    (0 < detAt p 1 n ∧ detAt p 1 n < detAt p 1 (n + 1)) ∧
    (detAt p 2 (n + 1) < detAt p 2 n ∧ detAt p 2 n < 0)

/-- Non-degenerate symmetric joint PMF: `P(0, 0, 0) = 1/4`, `P(1, 1, 1) = 3/4`. -/
private noncomputable def witnessBool : PMF Bool :=
  PMF.ofFintype (fun b => if b then (3 / 4 : ENNReal) else (1 / 4 : ENNReal)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div]
    have h4 : (3 : ENNReal) + 1 = 4 := by norm_num
    rw [h4]
    exact ENNReal.div_self (by norm_num) (by norm_num))

noncomputable def witnessPMF : PMF Claims :=
  witnessBool.map fun b =>
    if b then (1, 1, 1) else (0, 0, 0)

private lemma mass_witness_proj (f : Claims → ℕ)
    (h0 : f (0, 0, 0) = 0) (h1 : f (1, 1, 1) = m) (hm : m ≠ 0) :
    mass witnessPMF f 0 = 1 / 4 ∧ mass witnessPMF f m = 3 / 4 ∧
    ∀ k, k ≠ 0 → k ≠ m → mass witnessPMF f k = 0 := by
  have hmap : ∀ k, (witnessPMF.map f) k =
      (witnessBool.map (fun b => if b then m else 0)) k := by
    intro k
    unfold witnessPMF
    rw [PMF.map_comp]
    have hfun : (f ∘ fun b : Bool => if b then (1, 1, 1) else (0, 0, 0)) =
        (fun b : Bool => if b then m else 0) := by
      funext b
      cases b <;> simp [h0, h1]
    rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · unfold mass
    rw [hmap 0, PMF.map_apply, tsum_fintype]
    simp [Ne.symm hm, witnessBool, PMF.ofFintype_apply]
  · unfold mass
    rw [hmap m, PMF.map_apply, tsum_fintype]
    simp [hm, witnessBool, PMF.ofFintype_apply]
  · intro k hk0 hkm
    unfold mass
    rw [hmap k, PMF.map_apply, tsum_fintype]
    simp [hk0, hkm]

theorem repair_mo_217457 : ¬ TargetMain := by
  intro h
  have ha := mass_witness_proj (fun v : Claims => v.1) rfl rfl (by decide : 1 ≠ 0)
  have hb := mass_witness_proj (fun v : Claims => v.2.1) rfl rfl (by decide : 1 ≠ 0)
  have hc := mass_witness_proj (fun v : Claims => v.2.2) rfl rfl (by decide : 1 ≠ 0)
  have hs := mass_witness_proj total rfl rfl (by decide : 3 ≠ 0)
  -- Non-degeneracy check: all marginals and total zero-mass equal 1/4 ∈ (0, 1)
  have hs0_pos : 0 < mass witnessPMF total 0 := by rw [hs.1]; norm_num
  have hs0_lt1 : mass witnessPMF total 0 < 1 := by rw [hs.1]; norm_num
  -- Evaluate α(0..3) and β(0..3) explicitly:
  have hα0 : alpha witnessPMF 0 = 1 := by simp [alpha, seq]
  have hα1 : alpha witnessPMF 1 = 0 := by simp [alpha, seq]
  have hα2 : alpha witnessPMF 2 = -16 := by simp [alpha, seq, hb.1, hc.1]; norm_num
  have hα3 : alpha witnessPMF 3 = 1 := by
    unfold alpha
    rw [seq]
    have hs1 : mass witnessPMF total 1 = 0 := hs.2.2 1 (by decide) (by decide)
    have hs2 : mass witnessPMF total 2 = 0 := hs.2.2 2 (by decide) (by decide)
    simp [seq, Fin.sum_univ_two, hs1, hs2, hs.1, ha.2.1]
    norm_num
  have hβ0 : beta witnessPMF 0 = 0 := by simp [beta, seq]
  have hβ1 : beta witnessPMF 1 = 1 := by simp [beta, seq]
  have hβ2 : beta witnessPMF 2 = -7 := by simp [beta, seq, hb.1, hc.1, hc.2.1]; norm_num
  have hβ3 : beta witnessPMF 3 = -3 / 16 := by
    unfold beta
    rw [seq]
    have hs1 : mass witnessPMF total 1 = 0 := hs.2.2 1 (by decide) (by decide)
    have hs2 : mass witnessPMF total 2 = 0 := hs.2.2 2 (by decide) (by decide)
    have ha2 : mass witnessPMF (fun v => v.1) 2 = 0 := ha.2.2 2 (by decide) (by decide)
    have hb2 : mass witnessPMF (fun v => v.2.1) 2 = 0 := hb.2.2 2 (by decide) (by decide)
    simp [seq, Fin.sum_univ_two, Finset.sum_range_succ, hs1, hs2, hs.1, ha.1, ha.2.1, ha2, hb.1, hb.2.1, hb2, hc.1]
    norm_num
  -- Now D(1) = 16 > 10 = D(2) refutes `detAt p 1 1 < detAt p 1 2`!
  have hD1 : detAt witnessPMF 1 1 = 16 := by
    unfold detAt; rw [hα1, hβ1, hα2, hβ2]; norm_num
  have hD2 : detAt witnessPMF 1 2 = 10 := by
    unfold detAt; rw [hα2, hβ2, hα3, hβ3]; norm_num
  have hcontra := (h witnessPMF hs0_pos hs0_lt1 1).1.2
  rw [hD1, hD2] at hcontra
  norm_num at hcontra

#print axioms repair_mo_217457

end SovereignBridge.MO217457_Repair
