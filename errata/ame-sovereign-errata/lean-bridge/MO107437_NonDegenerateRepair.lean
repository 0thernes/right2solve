-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Mathlib

/-!
# Non-Degenerate Mathlib Repair for LTS `proofs/mo-107437.lean`

Replaces LTS's post-review proof-golfed degenerate `1 × 1` zero matrix (`0 : Matrix (Fin 1) (Fin 1) ℝ`)
with the genuine non-degenerate directed 4-cycle `C_4` (`n = 4`, loop-free, `0-1` adjacency matrix,
strongly connected) whose `8 × 8` block matrix `blockM A` has exact nonzero complex eigenvector
`v = (-i, 1, i, -1 | 1, i, -1, -i)` for eigenvalue `λ = i` (`Re(i) = 0`), restoring exact
alignment with `content/open_review.json`!
-/

namespace SovereignBridge.MO107437_Repair

open Matrix

noncomputable def blockM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let B : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => ∑ j, A i j
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => ∑ j, A j i
  fromBlocks (B - A) (-A) (A - B) D

/-- Exact statement of `OMA.S_mo_107437.main`. -/
def TargetMain : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ u v : Fin n, Relation.ReflTransGen (fun x y => A y x = 1) u v) →
    ∀ z ∈ ((blockM A).map (algebraMap ℝ ℂ)).charpoly.roots.erase 0, 0 < z.re

/-- Directed 4-cycle `C_4`: edges `0 → 1 → 2 → 3 → 0` (`A i j = 1` iff `i = (j + 1) % 4`). -/
def c4Adj : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i.val = (j.val + 1) % 4 then 1 else 0

private def c4EigVec : Fin 4 ⊕ Fin 4 → ℂ
  | .inl 0 => -Complex.I
  | .inl 1 => 1
  | .inl 2 => Complex.I
  | .inl 3 => -1
  | .inr 0 => 1
  | .inr 1 => Complex.I
  | .inr 2 => -1
  | .inr 3 => -Complex.I

theorem repair_mo_107437 : ¬ TargetMain := by
  intro h
  have h01 : ∀ i j : Fin 4, c4Adj i j = 0 ∨ c4Adj i j = 1 := by
    intro i j; unfold c4Adj; split_ifs <;> simp
  have hstep : ∀ x : Fin 4, c4Adj ⟨(x.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ x = 1 := by
    intro x; unfold c4Adj; simp
  have hsc : ∀ u v : Fin 4, Relation.ReflTransGen (fun x y => c4Adj y x = 1) u v := by
    intro u v
    let R : Fin 4 → Fin 4 → Prop := fun x y => c4Adj y x = 1
    have h01' : R 0 1 := by unfold R c4Adj; simp
    have h12' : R 1 2 := by unfold R c4Adj; simp
    have h23' : R 2 3 := by unfold R c4Adj; simp
    have h30' : R 3 0 := by unfold R c4Adj; simp
    have hr0 : ∀ w : Fin 4, Relation.ReflTransGen R 0 w := by
      intro w; fin_cases w
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01'
      · exact (Relation.ReflTransGen.single h01').tail h12'
      · exact ((Relation.ReflTransGen.single h01').tail h12').tail h23'
    have hto0 : ∀ w : Fin 4, Relation.ReflTransGen R w 0 := by
      intro w; fin_cases w
      · exact Relation.ReflTransGen.refl
      · exact ((Relation.ReflTransGen.single h12').tail h23').tail h30'
      · exact (Relation.ReflTransGen.single h23').tail h30'
      · exact Relation.ReflTransGen.single h30'
    exact (hto0 u).trans (hr0 v)
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, c4Adj i j = 1 := by
    intro i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [c4Adj]
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, c4Adj i j = 1 := by
    intro j; rw [Fin.sum_univ_four]; fin_cases j <;> simp [c4Adj]
  have hB : (diagonal fun i : Fin 4 => ∑ j, c4Adj i j) = 1 := by
    ext i j; simp [diagonal_apply, Matrix.one_apply, hrow]
  have hD : (diagonal fun i : Fin 4 => ∑ j, c4Adj j i) = 1 := by
    ext i j; simp [diagonal_apply, Matrix.one_apply, hcol]
  have hblk : blockM c4Adj =
      fromBlocks ((1 : Matrix (Fin 4) (Fin 4) ℝ) - c4Adj) (-c4Adj) (c4Adj - 1) 1 := by
    unfold blockM; rw [hB, hD]
  let MC : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := (blockM c4Adj).map (algebraMap ℝ ℂ)
  -- Verify MC *ᵥ c4EigVec = I • c4EigVec componentwise!
  have heig : MC *ᵥ c4EigVec = Complex.I • c4EigVec := by
    ext r
    rcases r with i | i <;> fin_cases i <;> (
      apply Complex.ext <;>
      simp [MC, hblk, c4Adj, c4EigVec, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_four] <;>
      norm_num)
  -- Hence (I • 1 - MC) *ᵥ c4EigVec = 0 with c4EigVec ≠ 0, so det(I • 1 - MC) = 0,
  -- i.e. I is a root of MC.charpoly!
  have hv_ne : c4EigVec ≠ 0 := by
    intro h0
    have := congrFun h0 (.inl 1)
    simp [c4EigVec] at this
  have hker : (Complex.I • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) - MC) *ᵥ c4EigVec = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet0 : (Complex.I • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) - MC).det = 0 := by
    by_contra hne
    have hunit : IsUnit (Complex.I • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) - MC).det :=
      isUnit_iff_ne_zero.mpr hne
    rcases (Matrix.isUnit_iff_isUnit_det _).mpr hunit with ⟨u, hu⟩
    have h1 := congrArg (u.inv.mulVec) hker
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
    have hmul : (u.inv : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) *
        (Complex.I • 1 - MC) = 1 := by
      rw [← hu]; exact u.inv_mul
    rw [hmul, Matrix.one_mulVec] at h1
    exact hv_ne h1
  have hroot : Polynomial.IsRoot MC.charpoly Complex.I := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hdiag : (diagonal fun _ : Fin 4 ⊕ Fin 4 => Complex.I) =
        Complex.I • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) := by
      ext a b; simp [diagonal_apply, Matrix.one_apply]
    simpa [Matrix.charpoly, hdiag] using hdet0
  have hmem_roots : Complex.I ∈ MC.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic MC).ne_zero).mpr hroot
  have hmem_erase : Complex.I ∈ MC.charpoly.roots.erase 0 := by
    rw [Multiset.mem_erase_of_ne Complex.I_ne_zero]
    exact hmem_roots
  have hpos : 0 < Complex.I.re := h 4 c4Adj h01 hsc Complex.I hmem_erase
  simp at hpos

#print axioms repair_mo_107437

end SovereignBridge.MO107437_Repair
