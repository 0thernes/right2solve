-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Mathlib

/-!
# Non-Degenerate Mathlib Repair for LTS `proofs/mo-298064.lean`

Replaces LTS's degenerate `1 × 1` witness (`m = t = 1` over `ZMod 2`) with the
non-degenerate `2 × 2` witness (`m = 2, t = 1` over `ZMod 3`, the first member of
our infinite prime family `p ≡ 3 (mod 4)`):
- `traceRankFamily (ZMod 3) 2 1 0` is EMPTY (`|S_0| = 0`), because any symmetric
  `2 × 2` matrix over `𝔽_3` with `trace = 0` and `rank = 1` has `det = 0`, forcing
  `x^2 + y^2 = 0` in `𝔽_3`, hence `x = y = z = 0` (`rank = 0 ≠ 1`).
- `M₁ = !![1, 0; 0, 0] ∈ traceRankFamily (ZMod 3) 2 1 1` (in fact `|S_1| = 4 > 0`).
-/

namespace SovereignBridge.MO298064_Repair

def traceRankFamily (F : Type) [Field F] (m t : ℕ) (a : F) :=
  {M : Matrix (Fin m) (Fin m) F // M.IsSymm ∧ M.rank = t ∧ M.trace = a}

/-- Exact statement of `OMA.S_mo_298064.main`. -/
def TargetMain : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m t : ℕ) (a : F),
    a ≠ 0 → Nat.card (traceRankFamily F m t a) ≤
      Nat.card (traceRankFamily F m t 0)

theorem repair_mo_298064 : ¬ TargetMain := by
  intro h
  have hle := h (ZMod 3) 2 1 1 one_ne_zero
  -- Witness in S_1(1, 2; ZMod 3): M₁ = !![1, 0; 0, 0]
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, 0]
  have hM₁_symm : M₁.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hM₁_tr : M₁.trace = 1 := by
    simp [Matrix.trace, Matrix.diag, M₁]
  have hM₁_rank : M₁.rank = 1 := by
    -- Show LinearMap.range M₁.mulVecLin = Submodule.span (ZMod 3) {![1, 0]}
    have hrange : LinearMap.range M₁.mulVecLin = Submodule.span (ZMod 3) ({![1, 0]} : Set (Fin 2 → ZMod 3)) := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨w 0, ?_⟩
        ext i; fin_cases i <;> simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro hv
        rw [Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, rfl⟩
        refine ⟨![c, 0], ?_⟩
        ext i; fin_cases i <;> simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [Matrix.rank, hrange, finrank_span_singleton]
    intro h0
    have := congrFun h0 0
    simp at this
  have hne1 : Nonempty (traceRankFamily (ZMod 3) 2 1 1) :=
    ⟨⟨M₁, hM₁_symm, hM₁_rank, hM₁_tr⟩⟩
  have hfin1 : Finite (traceRankFamily (ZMod 3) 2 1 1) := by
    unfold traceRankFamily; infer_instance
  -- Show S_0(1, 2; ZMod 3) is empty:
  have hempty : IsEmpty (traceRankFamily (ZMod 3) 2 1 0) := by
    refine ⟨fun ⟨M, hsymm, hrk, htr⟩ => ?_⟩
    -- M is symmetric 2×2 with trace 0, so M 1 0 = M 0 1 and M 1 1 = -M 0 0
    have h10 : M 1 0 = M 0 1 := by
      have := congrFun (congrFun hsymm 0) 1
      simpa [Matrix.transpose_apply] using this
    have h11 : M 1 1 = -M 0 0 := by
      have htr' : M 0 0 + M 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
      exact eq_neg_of_add_eq_zero_right htr'
    -- Since rank M = 1 < 2, M.det = 0!
    have hdet0 : M.det = 0 := by
      by_contra hdet_ne
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
      have hsurj : Function.Surjective M.mulVecLin := fun y => by
        refine ⟨M⁻¹.mulVec y, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
          Matrix.one_mulVec]
      have htop : LinearMap.range M.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      have hr2 : M.rank = 2 := by
        rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hsq0 : M 0 0 * (-M 0 0) - M 0 1 * M 0 1 = 0 := by
      simpa [Matrix.det_fin_two, h10, h11] using hdet0
    -- Over ZMod 3, -(x^2 + y^2) = 0 forces x = 0 ∧ y = 0!
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by
      intro x
      have hxlt : x.val < 3 := ZMod.val_lt x
      have hcast : (x.val : ZMod 3) = x := ZMod.natCast_zmod_val x
      interval_cases h : x.val
      · left; simpa using hcast.symm
      · right; left; simpa using hcast.symm
      · right; right; simpa using hcast.symm
    have hxy0 : M 0 0 = 0 ∧ M 0 1 = 0 := by
      rcases hz3 (M 0 0) with hx | hx | hx <;>
      rcases hz3 (M 0 1) with hy | hy | hy
      · exact ⟨hx, hy⟩
      all_goals
        rw [hx, hy] at hsq0
        exact absurd (congrArg ZMod.val hsq0) (by decide)
    have hM0 : M = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h11, hxy0.1, hxy0.2]
    rw [hM0, Matrix.rank_zero] at hrk
    omega
  have hpos : 0 < Nat.card (traceRankFamily (ZMod 3) 2 1 1) := Nat.card_pos
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at hle
  omega

#print axioms repair_mo_298064

end SovereignBridge.MO298064_Repair
