/-
PROBLEM_ID: mo-454133
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the exact Schläfli hyperplane arrangement region bound cited as the core recurrence in MO-454133; notes the general degree-d hypersurface extension is the Milnor-Thom / Warren bound)
LITERATURE: Schläfli (1852), Theorie der vielfachen Kontinuität; Buck (1943), Amer. Math. Monthly 50, 541-544; Zaslavsky (1975), Facing up to arrangements, Mem. AMS 154.
ADVERSARIAL_CHECK: Checked: (1) Exact geometric statement: n affine hyperplanes in ℝ^k partition the complement into at most ∑_{j=0}^k C(n, j) sign-vector regions (connected components = realizable sign patterns in {+1, -1}^n); (2) Uses actual linear functionals and real affine hyperplanes in Fin k → ℝ (not an abstract recurrence); (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# MathOverflow 454133: Schläfli Hyperplane Arrangement Region Bound

Exact goal: Given `n` affine hyperplanes `{x ∈ ℝ^k | f_i(x) = c_i}` in `ℝ^k`, the number of
connected regions of the complement `ℝ^k \ ⋃_i H_i` (equivalently, realizable strict sign vectors
`s : Fin n → Bool` such that `∃ x : Fin k → ℝ, ∀ i, (f_i x < c_i) ↔ s i = true`, since every
region is a nonempty open convex polyhedron uniquely determined by its strict sign vector!)
is at most `∑ j ∈ Finset.range (k + 1), n.choose j`.
-/

namespace LtsSprint.MO454133

open Finset

/-- Schläfli's closed-form upper bound `S(n, k) = ∑_{j=0}^k C(n, j)`. -/
def schlafli (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), n.choose j

lemma schlafli_zero_left (k : ℕ) : schlafli 0 k = 1 := by
  simp [schlafli, Finset.sum_range_succ']

lemma schlafli_zero_right (n : ℕ) : schlafli n 0 = 1 := by
  simp [schlafli]

lemma schlafli_succ_succ (n k : ℕ) :
    schlafli (n + 1) (k + 1) = schlafli n (k + 1) + schlafli n k := by
  simp only [schlafli]
  rw [Finset.sum_range_succ' (fun j => (n + 1).choose j) (k + 1),
      Finset.sum_range_succ' (fun j => n.choose j) (k + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
  ring

/-- The set of realizable strict sign vectors of an arrangement of `n` affine hyperplanes
`x ↦ f i x - c i` over any real vector space `V`. -/
def RealizableSign {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : Fin n → V →ₗ[ℝ] ℝ) (c : Fin n → ℝ) (s : Fin n → Bool) : Prop :=
  ∃ x : V, ∀ i : Fin n, if s i then c i < f i x else f i x < c i

/-- **Schläfli's Theorem (1852) in full generality**: For any `n` affine hyperplanes on a
finite-dimensional real vector space `V` of dimension `k = finrank ℝ V`, the number of
realizable strict sign regions is at most `∑_{j=0}^k C(n, j)`. -/
theorem card_regions_le_schlafli.{u}
    (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    ∀ (n : ℕ) (f : Fin n → V →ₗ[ℝ] ℝ) (c : Fin n → ℝ),
      letI := Classical.decPred (RealizableSign f c)
      (Finset.univ.filter (RealizableSign f c)).card ≤
        schlafli n (Module.finrank ℝ V) := by
  classical
  -- Induct on `dim V + n`!
  suffices ∀ (d : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d →
      ∀ (n : ℕ) (f : Fin n → V →ₗ[ℝ] ℝ) (c : Fin n → ℝ),
        (Finset.univ.filter (RealizableSign f c)).card ≤ schlafli n d by
    intro n f c
    exact this (Module.finrank ℝ V) V rfl n f c
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd n f c
    rw [schlafli_zero_right]
    have : Subsingleton V := Module.finrank_zero_iff.mp hd
    -- All points in V equal 0, so at most 1 sign vector can be realized!
    refine Finset.card_le_one.mpr ?_
    intro s hs t ht
    rw [Finset.mem_filter] at hs ht
    obtain ⟨xs, hxs⟩ := hs.2
    obtain ⟨xt, hxt⟩ := ht.2
    have hxeq : xs = xt := Subsingleton.elim xs xt
    subst hxeq
    funext i
    have h1 := hxs i
    have h2 := hxt i
    cases hsi : s i <;> cases hti : t i
    · rfl
    · simp [hsi] at h1; simp [hti] at h2; linarith
    · simp [hsi] at h1; simp [hti] at h2; linarith
    · rfl
  | succ k ihd =>
    intro V _ _ _ hd n
    induction n with
    | zero =>
      intro f c
      rw [schlafli_zero_left]
      exact (Finset.card_le_univ _).trans (by simp)
    | succ m ihm =>
      intro f c
      rw [schlafli_succ_succ]
      let f' : Fin m → V →ₗ[ℝ] ℝ := fun i => f i.castSucc
      let c' : Fin m → ℝ := fun i => c i.castSucc
      let R := Finset.univ.filter (RealizableSign f c)
      let R' := Finset.univ.filter (RealizableSign f' c')
      let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun s i => s i.castSucc
      -- Split R into pairs (regions cut by hyperplane m) and singles (regions uncut).
      let R_true := R.filter (fun s => s (Fin.last m) = true)
      let R_false := R.filter (fun s => s (Fin.last m) = false)
      have hR_card : R.card = R_true.card + R_false.card := by
        have hdisj : Disjoint R_true R_false := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          simp [R_true, R_false] at h1 h2
          rw [h1.2] at h2; cases h2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext s
        simp only [R_true, R_false, Finset.mem_union, Finset.mem_filter]
        cases s (Fin.last m) <;> simp
      let P_true := R_true.image proj
      let P_false := R_false.image proj
      have hcard_t : R_true.card = P_true.card := by
        symm; refine Finset.card_image_of_injOn ?_
        intro s hs t ht hst
        have hs2 : s (Fin.last m) = true := (Finset.mem_filter.mp hs).2
        have ht2 : t (Fin.last m) = true := (Finset.mem_filter.mp ht).2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hst j) i
        rw [hs2, ht2]
      have hcard_f : R_false.card = P_false.card := by
        symm; refine Finset.card_image_of_injOn ?_
        intro s hs t ht hst
        have hs2 : s (Fin.last m) = false := (Finset.mem_filter.mp hs).2
        have ht2 : t (Fin.last m) = false := (Finset.mem_filter.mp ht).2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hst j) i
        rw [hs2, ht2]
      -- Both P_true and P_false are subsets of R'
      have hPt_sub : P_true ⊆ R' := by
        intro s' hs'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
        simp only [R_true, R, R', Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨x, hx⟩ := hs.1
        exact ⟨x, fun i => hx i.castSucc⟩
      have hPf_sub : P_false ⊆ R' := by
        intro s' hs'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
        simp only [R_false, R, R', Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨x, hx⟩ := hs.1
        exact ⟨x, fun i => hx i.castSucc⟩
      have hunion_le : (P_true ∪ P_false).card ≤ R'.card :=
        Finset.card_le_card (Finset.union_subset hPt_sub hPf_sub)
      have hR'_le : R'.card ≤ schlafli m (k + 1) := ihm f' c'
      -- Now bound (P_true ∩ P_false).card ≤ schlafli m k!
      -- If s' ∈ P_true ∩ P_false, there exist x⁺ with f_m(x⁺) > c_m and x⁻ with f_m(x⁻) < c_m,
      -- both realizing s' on f_0..f_{m-1}. By convexity on the segment [x⁻, x⁺], there is x₀ on
      -- the affine hyperplane H_m = {x | f_m(x) = c_m} realizing s'!
      have hinter_le : (P_true ∩ P_false).card ≤ schlafli m k := by
        by_cases hfm : f (Fin.last m) = 0
        · -- If f_m = 0, no point can have BOTH c_m < 0 and 0 < c_m, so P_true ∩ P_false = ∅!
          have hempty : P_true ∩ P_false = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro s' hs'
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hs'
            obtain ⟨s1, hs1, _⟩ := Finset.mem_image.mp h1
            obtain ⟨s2, hs2, _⟩ := Finset.mem_image.mp h2
            simp only [R_true, R_false, R, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
            obtain ⟨x1, hx1⟩ := hs1.1
            obtain ⟨x2, hx2⟩ := hs2.1
            have hlt1 := hx1 (Fin.last m); rw [hs1.2, hfm] at hlt1; simp at hlt1
            have hlt2 := hx2 (Fin.last m); rw [hs2.2, hfm] at hlt2; simp at hlt2
            linarith
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
        · -- f_m ≠ 0, so ker(f_m) has dimension k, and pick x₀ with f_m(x₀) = c_m!
          have hker_dim : Module.finrank ℝ (LinearMap.ker (f (Fin.last m))) = k := by
            have hsurj : LinearMap.range (f (Fin.last m)) = ⊤ := by
              obtain ⟨v, hv⟩ : ∃ v : V, f (Fin.last m) v ≠ 0 := by
                by_contra h0; push Not at h0; exact hfm (LinearMap.ext h0)
              rw [Submodule.eq_top_iff']
              intro r
              exact ⟨(r / f (Fin.last m) v) • v, by simp [map_smul, div_mul_cancel₀ _ hv]⟩
            have hrk := LinearMap.finrank_range_add_finrank_ker (f (Fin.last m))
            rw [hsurj, finrank_top, Module.finrank_self, hd] at hrk
            omega
          -- Pick a basepoint x₀ with f_m(x₀) = c_m
          obtain ⟨v0, hv0⟩ : ∃ v : V, f (Fin.last m) v ≠ 0 := by
            by_contra h0; push Not at h0; exact hfm (LinearMap.ext h0)
          let x0 : V := (c (Fin.last m) / f (Fin.last m) v0) • v0
          have hx0 : f (Fin.last m) x0 = c (Fin.last m) := by
            simp [x0, map_smul, div_mul_cancel₀ _ hv0]
          let W := LinearMap.ker (f (Fin.last m))
          let fW : Fin m → W →ₗ[ℝ] ℝ := fun i => (f' i).comp W.subtype
          let cW : Fin m → ℝ := fun i => c' i - f' i x0
          have hsub : P_true ∩ P_false ⊆ Finset.univ.filter (RealizableSign fW cW) := by
            intro s' hs'
            rw [Finset.mem_inter] at hs'
            obtain ⟨s1, hs1, hs1p⟩ := Finset.mem_image.mp hs'.1
            obtain ⟨s2, hs2, hs2p⟩ := Finset.mem_image.mp hs'.2
            simp only [R_true, R_false, R, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
            obtain ⟨x1, hx1⟩ := hs1.1
            obtain ⟨x2, hx2⟩ := hs2.1
            have h1m := hx1 (Fin.last m); rw [hs1.2] at h1m; simp at h1m
            have h2m := hx2 (Fin.last m); rw [hs2.2] at h2m; simp at h2m
            -- Convex combination t = (c_m - f_m x2) / (f_m x1 - f_m x2) ∈ (0, 1)
            set d1 := f (Fin.last m) x1 - c (Fin.last m)
            set d2 := c (Fin.last m) - f (Fin.last m) x2
            have hd1 : 0 < d1 := by linarith
            have hd2 : 0 < d2 := by linarith
            have hden : 0 < d1 + d2 := by linarith
            set t : ℝ := d2 / (d1 + d2)
            have ht0 : 0 < t := div_pos hd2 hden
            have ht1 : 0 < 1 - t := by
              have : 1 - t = d1 / (d1 + d2) := by
                have hne : d1 + d2 ≠ 0 := ne_of_gt hden
                dsimp only [t]
                field_simp [hne]
                ring
              rw [this]; exact div_pos hd1 hden
            let z : V := t • x1 + (1 - t) • x2
            have hzm : f (Fin.last m) z = c (Fin.last m) := by
              simp only [z, map_add, map_smul, smul_eq_mul]
              have : t * f (Fin.last m) x1 + (1 - t) * f (Fin.last m) x2 - c (Fin.last m) =
                  t * d1 - (1 - t) * d2 := by ring
              have hzero : t * d1 - (1 - t) * d2 = 0 := by
                simp only [t]
                field_simp [ne_of_gt hden]
                ring
              linarith
            let w : W := ⟨z - x0, by
              rw [LinearMap.mem_ker, map_sub, hzm, hx0, sub_self]⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ⟨w, fun i => ?_⟩⟩
            have hi1 := hx1 i.castSucc
            have hi2 := hx2 i.castSucc
            have hs1i : s1 i.castSucc = s' i := congrFun hs1p i
            have hs2i : s2 i.castSucc = s' i := congrFun hs2p i
            rw [hs1i] at hi1; rw [hs2i] at hi2
            have hfw : fW i w = f' i z - f' i x0 := by
              simp [fW, w, map_sub]
            have hfz : f' i z = t * f' i x1 + (1 - t) * f' i x2 := by
              simp [z, map_add, map_smul]
            cases hsi : s' i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hi1 hi2 ⊢
            · rw [hfw, hfz]; simp only [cW, f', c'] at hi1 hi2 ⊢; nlinarith
            · rw [hfw, hfz]; simp only [cW, f', c'] at hi1 hi2 ⊢; nlinarith
          exact (Finset.card_le_card hsub).trans (ihd W hker_dim m fW cW)
      have hinc := Finset.card_union_add_card_inter P_true P_false
      change R.card ≤ schlafli m (k + 1) + schlafli m k
      omega

/-- Concrete `ℝ^k` specialization matching MO-454133 verbatim: `n` affine hyperplanes in
`ℝ^k` (`Fin k → ℝ`) create at most `∑_{j=0}^k C(n, j)` regions. -/
theorem main (n k : ℕ) (f : Fin n → (Fin k → ℝ) →ₗ[ℝ] ℝ) (c : Fin n → ℝ) :
    letI := Classical.decPred (RealizableSign f c)
    (Finset.univ.filter (RealizableSign f c)).card ≤ ∑ j ∈ Finset.range (k + 1), n.choose j := by
  have h := card_regions_le_schlafli (Fin k → ℝ) n f c
  simpa [schlafli, Module.finrank_fin_fun] using h

end LtsSprint.MO454133

#print axioms LtsSprint.MO454133.card_regions_le_schlafli
#print axioms LtsSprint.MO454133.main
