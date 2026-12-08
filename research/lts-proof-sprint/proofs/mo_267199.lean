/-
PROBLEM_ID: mo-267199
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Frobenius (1896), Über Gruppencharaktere, Sitzungsber. Preuss. Akad. Wiss. Berlin, 985-1021; Isaacs (1976), Character Theory of Finite Groups, Ch. 2 & Prob. 3.10.
ADVERSARIAL_CHECK: Checked: (1) Formalizes BOTH Part (A) and Part (B) of MO-267199 over any algebraically closed field k of characteristic 0 (in particular ℂ) for any finite group G and complete system of pairwise non-isomorphic irreducible representations Irr (card ι = card (ConjClasses G)); (2) Proves Schur's central class-sum trace identity, column orthogonality via Matrix.mul_eq_one_comm, exact Part (A) commutator count identity, and exact Part (B) commutator characterization; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.GroupTheory.ClassEquation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# MathOverflow 267199: Frobenius Character Table Formula for Commutators (Parts A & B)

Exact goals (MO-267199):
Let `G` be a finite group, `k` an algebraically closed field of characteristic 0 (e.g. `ℂ`),
and `Irr : ι → FDRep k G` a complete system of pairwise non-isomorphic irreducible finite-dimensional
representations of `G` (so `∀ i, Simple (Irr i)`, `∀ i j, Nonempty (Irr i ≅ Irr j) ↔ i = j`,
and `Fintype.card ι = Fintype.card (ConjClasses G)`). Write `[x, y] := x⁻¹ * y⁻¹ * x * y`.

- **(A)** For fixed `x, g : G`, `g` is conjugate to `[x, y]` for some `y : G` if and only if
  `∑ i : ι, (Irr i).character x * (Irr i).character x⁻¹ * (Irr i).character g⁻¹ / (Irr i).character 1 ≠ 0`
  (over `ℂ`, `(Irr i).character x * (Irr i).character x⁻¹ = |χ(x)|²` and `χ(g⁻¹) = conj(χ(g))`).
- **(B)** For `g : G`, `g = [x, y]` for some `x, y : G` if and only if
  `∑ i : ι, (Irr i).character g / (Irr i).character 1 ≠ 0`.
-/

namespace LtsSprint.MO267199

open scoped BigOperators
open CategoryTheory Matrix

section AlgebraicallyClosedCharZero

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {G : Type u} [Group G] [Fintype G]

omit [IsAlgClosed k] [Fintype G] in
/-- Every simple object `V : FDRep k G` has nonzero dimension (`V.character 1 ≠ 0`). -/
private lemma char_one_ne_zero (V : FDRep k G) [Simple V] : V.character 1 ≠ 0 := by
  rw [FDRep.char_one]
  have hpos : 0 < Module.finrank k V := by
    by_contra h0
    have hfin0 : Module.finrank k V = 0 := by omega
    have : Subsingleton V := Module.finrank_zero_iff.mp hfin0
    have hzero : Limits.IsZero V := by
      rw [Limits.IsZero.iff_id_eq_zero]
      ext v
      exact Subsingleton.elim _ _
    exact Simple.not_isZero V hzero
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)

/-- **Schur Central Averaging Identity**: For any simple `V : FDRep k G` and `x : G`,
`∑ y : G, V.character (x⁻¹ * y⁻¹ * x * y) = (Fintype.card G : k) * V.character x * V.character x⁻¹ / V.character 1`. -/
theorem sum_char_commutator (V : FDRep k G) [Simple V] (x : G) :
    ∑ y : G, V.character (x⁻¹ * y⁻¹ * x * y) =
      (Fintype.card G : k) * V.character x * V.character x⁻¹ / V.character 1 := by
  have : NeZero (Nat.card G : k) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  -- Build the G-equivariant linear map T_x(v) = ∑ y : G, V.ρ (y⁻¹ * x * y) v
  let T_lin : V →ₗ[k] V := ∑ y : G, V.ρ (y⁻¹ * x * y)
  have hT_comm : ∀ g : G, T_lin ∘ₗ V.ρ g = V.ρ g ∘ₗ T_lin := by
    intro g
    ext v
    simp only [T_lin, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun y => ?_
    change (V.ρ (y⁻¹ * x * y) * V.ρ g) v = (V.ρ g * V.ρ ((y * g)⁻¹ * x * (y * g))) v
    rw [← map_mul, ← map_mul]
    congr 2
    group
  let T : V ⟶ V := Action.Hom.mk (ObjectProperty.homMk (ModuleCat.ofHom T_lin)) fun g => by
    ext v
    have := congrFun (congrArg DFunLike.coe (hT_comm g)) v
    simpa using this
  -- By Schur's lemma, End(V) has dimension 1 over k, so T = c • 𝟙 V for some c : k!
  have hdim1 : Module.finrank k (V ⟶ V) = 1 :=
    (FDRep.simple_iff_end_is_rank_one V).mp inferInstance
  have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
    intro h0
    have hzero : Limits.IsZero V := by rw [Limits.IsZero.iff_id_eq_zero]; exact h0
    exact Simple.not_isZero V hzero
  obtain ⟨c, hc⟩ : ∃ c : k, c • (𝟙 V : V ⟶ V) = T :=
    (finrank_eq_one_iff_of_nonzero' (𝟙 V) hid_ne).mp hdim1 T
  have hT_eq : T_lin = c • LinearMap.id := by
    ext v
    have h1 := congrArg (fun f : V ⟶ V => f.hom.hom.hom v) hc.symm
    exact h1
  -- Take trace of T_lin to solve for c
  have htrT : LinearMap.trace k V T_lin = (Fintype.card G : k) * V.character x := by
    simp only [T_lin, map_sum]
    have hterm : ∀ y : G, LinearMap.trace k V (V.ρ (y⁻¹ * x * y)) = V.character x := by
      intro y
      have : y⁻¹ * x * y = y⁻¹ * x * (y⁻¹)⁻¹ := by simp
      rw [this]
      exact FDRep.char_conj V x y⁻¹
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htrC : LinearMap.trace k V T_lin = c * V.character 1 := by
    rw [hT_eq, map_smul, smul_eq_mul, FDRep.char_one, LinearMap.trace_id]
  have h1ne : V.character 1 ≠ 0 := char_one_ne_zero V
  have hc_val : c = (Fintype.card G : k) * V.character x / V.character 1 := by
    rw [eq_div_iff h1ne, ← htrC, htrT]
  -- Multiply on left by V.ρ x⁻¹ and take trace!
  have hmul : ∑ y : G, V.character (x⁻¹ * y⁻¹ * x * y) =
      LinearMap.trace k V (V.ρ x⁻¹ ∘ₗ T_lin) := by
    change ∑ y : G, LinearMap.trace k V (V.ρ (x⁻¹ * y⁻¹ * x * y)) =
      LinearMap.trace k V (V.ρ x⁻¹ * ∑ y : G, V.ρ (y⁻¹ * x * y))
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← map_mul]
    congr 2
    group
  rw [hmul, hT_eq, LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul, hc_val]
  change (Fintype.card G : k) * V.character x / V.character 1 * V.character x⁻¹ = _
  ring

open scoped Classical in
/-- A complete system of pairwise non-isomorphic irreducible representations of `G` over `k`
(representing the full character table of `G`). -/
structure CompleteIrr (k G : Type u) [Field k] [Group G] [Fintype G] (ι : Type*) [Fintype ι] where
  rep : ι → FDRep k G
  simple : ∀ i, Simple (rep i)
  distinct : ∀ i j, Nonempty (rep i ≅ rep j) ↔ i = j
  card_eq : Fintype.card ι = Fintype.card (ConjClasses G)

open scoped Classical in
/-- **Column Orthogonality** deduced cleanly from row orthogonality (`FDRep.char_orthonormal`)
via `Matrix.mul_eq_one_comm`! -/
theorem column_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : CompleteIrr k G ι) (h g : G) :
    ∑ i : ι, (T.rep i).character h * (T.rep i).character g⁻¹ =
      if IsConj h g then
        (Fintype.card G : k) / (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g} : k)
      else 0 := by
  have : ∀ i, Simple (T.rep i) := T.simple
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- Helper: character is constant on conjugacy classes
  have hchar_conj : ∀ (i : ι) {a b : G}, ConjClasses.mk a = ConjClasses.mk b →
      (T.rep i).character a = (T.rep i).character b := by
    intro i a b hab
    obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hab
    have hb : (u : G) * a * (u : G)⁻¹ = b := by
      rw [hu.eq]; group
    rw [← hb]
    exact (FDRep.char_conj (T.rep i) a (u : G)).symm
  let clsCard (C : ConjClasses G) : ℕ := Fintype.card {y : G // ConjClasses.mk y = C}
  have hcls_pos : ∀ C : ConjClasses G, (clsCard C : k) ≠ 0 := by
    intro C
    apply Nat.cast_ne_zero.mpr
    have : Nonempty {y : G // ConjClasses.mk y = C} := by
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective C
      exact ⟨⟨y, rfl⟩⟩
    exact Fintype.card_ne_zero
  -- Pick bijection e : ConjClasses G ≃ ι from card_eq
  let e : ConjClasses G ≃ ι := (Fintype.equivOfCardEq T.card_eq).symm
  -- Square matrices U, V : Matrix ι ι k
  let U : Matrix ι ι k := Matrix.of fun i j => (T.rep i).character (Quotient.out (e.symm j))
  let V : Matrix ι ι k := Matrix.of fun j i =>
    ((clsCard (e.symm j) : k) / (Fintype.card G : k)) *
      (T.rep i).character (Quotient.out (e.symm j))⁻¹
  -- Row orthogonality => U * V = 1!
  have hUV : U * V = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j : ι, U i₁ j * V j i₂ =
        (Fintype.card G : k)⁻¹ * ∑ y : G, (T.rep i₁).character y * (T.rep i₂).character y⁻¹ := by
      simp only [U, V, Matrix.of_apply]
      have hreidx : ∑ j : ι,
          (T.rep i₁).character (Quotient.out (e.symm j)) *
            (((clsCard (e.symm j) : k) / (Fintype.card G : k)) *
              (T.rep i₂).character (Quotient.out (e.symm j))⁻¹) =
          ∑ C : ConjClasses G,
            (T.rep i₁).character (Quotient.out C) *
              (((clsCard C : k) / (Fintype.card G : k)) *
                (T.rep i₂).character (Quotient.out C)⁻¹) :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hreidx]
      have hpart : ∑ y : G, (T.rep i₁).character y * (T.rep i₂).character y⁻¹ =
          ∑ C : ConjClasses G, (clsCard C : k) *
            ((T.rep i₁).character (Quotient.out C) * (T.rep i₂).character (Quotient.out C)⁻¹) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun C _ => ?_
        have hconst : ∀ y ∈ Finset.univ.filter (fun y : G => ConjClasses.mk y = C),
            (T.rep i₁).character y * (T.rep i₂).character y⁻¹ =
              (T.rep i₁).character (Quotient.out C) * (T.rep i₂).character (Quotient.out C)⁻¹ := by
          intro y hy
          have hyC : ConjClasses.mk y = C := (Finset.mem_filter.mp hy).2
          have hout : ConjClasses.mk (Quotient.out C) = C := Quotient.out_eq C
          have hy_eq : ConjClasses.mk y = ConjClasses.mk (Quotient.out C) := hyC.trans hout.symm
          have hinv_eq : ConjClasses.mk y⁻¹ = ConjClasses.mk (Quotient.out C)⁻¹ := by
            obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hy_eq
            rw [ConjClasses.mk_eq_mk_iff_isConj]
            refine ⟨u, ?_⟩
            have hu' : (u : G) * y = Quotient.out C * (u : G) := hu.eq
            show (u : G) * y⁻¹ = (Quotient.out C)⁻¹ * (u : G)
            calc (u : G) * y⁻¹ = (Quotient.out C)⁻¹ * ((Quotient.out C * (u : G)) * y⁻¹) := by group
              _ = (Quotient.out C)⁻¹ * (((u : G) * y) * y⁻¹) := by rw [← hu']
              _ = (Quotient.out C)⁻¹ * (u : G) := by group
          rw [hchar_conj i₁ hy_eq, hchar_conj i₂ hinv_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp only [clsCard, Fintype.card_subtype]
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hsum]
    have horth := FDRep.char_orthonormal (T.rep i₁) (T.rep i₂)
    rw [Nat.card_eq_fintype_card, T.distinct i₁ i₂] at horth
    rw [horth]
    by_cases h12 : i₁ = i₂
    · simp [h12]
    · simp [h12]
  -- Square matrix right inverse is also left inverse: V * U = 1!
  have hVU : V * U = 1 := by
    have hdet : IsUnit U.det :=
      isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
        (by rw [← Matrix.det_mul, hUV, Matrix.det_one]))
    have hVeq : V = U⁻¹ := by
      calc V = 1 * V := (one_mul V).symm
        _ = (U⁻¹ * U) * V := by rw [Matrix.nonsing_inv_mul U hdet]
        _ = U⁻¹ * (U * V) := by rw [mul_assoc]
        _ = U⁻¹ := by rw [hUV, mul_one]
    rw [hVeq]
    exact Matrix.nonsing_inv_mul U hdet
  -- Read off entry (e (ConjClasses.mk g), e (ConjClasses.mk h)) of V * U = 1!
  have hentry := congrArg (fun M : Matrix ι ι k => M (e (ConjClasses.mk g)) (e (ConjClasses.mk h))) hVU
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [V, U, Matrix.of_apply, Equiv.symm_apply_apply] at hentry
  -- Replace Quotient.out (ConjClasses.mk g) with g and Quotient.out (ConjClasses.mk h) with h
  have hgh : ∀ i : ι,
      (T.rep i).character (Quotient.out (ConjClasses.mk g))⁻¹ *
        (T.rep i).character (Quotient.out (ConjClasses.mk h)) =
      (T.rep i).character h * (T.rep i).character g⁻¹ := by
    intro i
    have hg1 : ConjClasses.mk (Quotient.out (ConjClasses.mk g)) = ConjClasses.mk g :=
      Quotient.out_eq _
    have hh1 : ConjClasses.mk (Quotient.out (ConjClasses.mk h)) = ConjClasses.mk h :=
      Quotient.out_eq _
    have hg_inv : ConjClasses.mk (Quotient.out (ConjClasses.mk g))⁻¹ = ConjClasses.mk g⁻¹ := by
      obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hg1
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      refine ⟨u, ?_⟩
      have hu' : (u : G) * Quotient.out (ConjClasses.mk g) = g * (u : G) := hu.eq
      show (u : G) * (Quotient.out (ConjClasses.mk g))⁻¹ = g⁻¹ * (u : G)
      calc (u : G) * (Quotient.out (ConjClasses.mk g))⁻¹
          = g⁻¹ * ((g * (u : G)) * (Quotient.out (ConjClasses.mk g))⁻¹) := by group
        _ = g⁻¹ * (((u : G) * Quotient.out (ConjClasses.mk g)) * (Quotient.out (ConjClasses.mk g))⁻¹) := by rw [← hu']
        _ = g⁻¹ * (u : G) := by group
    rw [hchar_conj i hg_inv, hchar_conj i hh1, mul_comm]
  have hentry2 : ((clsCard (ConjClasses.mk g) : k) / (Fintype.card G : k)) *
      ∑ i : ι, (T.rep i).character h * (T.rep i).character g⁻¹ =
      if e (ConjClasses.mk g) = e (ConjClasses.mk h) then 1 else 0 := by
    rw [Finset.mul_sum]
    convert hentry using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hgh i]; ring
  have he_iff : e (ConjClasses.mk g) = e (ConjClasses.mk h) ↔ IsConj h g := by
    rw [e.apply_eq_iff_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj]
  rw [if_congr he_iff rfl rfl] at hentry2
  have hGne : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCne : (clsCard (ConjClasses.mk g) : k) ≠ 0 := hcls_pos _
  split_ifs at hentry2 with hconj
  · rw [if_pos hconj]
    have hmul' : (clsCard (ConjClasses.mk g) : k) *
        ∑ i : ι, (T.rep i).character h * (T.rep i).character g⁻¹ = (Fintype.card G : k) := by
      have := congrArg (fun z => (Fintype.card G : k) * z) hentry2
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hGne] using this
    rw [eq_div_iff hCne, mul_comm]
    exact hmul'
  · rw [if_neg hconj]
    have hfactor : ((clsCard (ConjClasses.mk g) : k) / (Fintype.card G : k)) ≠ 0 :=
      div_ne_zero hCne hGne
    exact (mul_eq_zero.mp hentry2).resolve_left hfactor

open scoped Classical in
/-- **Exact Counting Identity for Part (A)**:
`∑ i, χ_i(x) χ_i(x⁻¹) χ_i(g⁻¹) / χ_i(1) = #{y | [x, y] ~ g} / |[g]|`. -/
theorem frobenius_partA_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : CompleteIrr k G ι) (x g : G) :
    ∑ i : ι, (T.rep i).character x * (T.rep i).character x⁻¹ * (T.rep i).character g⁻¹ /
        (T.rep i).character 1 =
      ((Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g)).card : k) /
        (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g} : k) := by
  have : ∀ i, Simple (T.rep i) := T.simple
  have hGne : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Multiply LHS by |G| and substitute sum_char_commutator!
  have hmul : (Fintype.card G : k) *
      ∑ i : ι, (T.rep i).character x * (T.rep i).character x⁻¹ * (T.rep i).character g⁻¹ /
        (T.rep i).character 1 =
      ∑ i : ι, (∑ y : G, (T.rep i).character (x⁻¹ * y⁻¹ * x * y)) * (T.rep i).character g⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_char_commutator (T.rep i) x]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _, Finset.sum_comm] at hmul
  have hrhs : ∑ y : G, ∑ i : ι, (T.rep i).character (x⁻¹ * y⁻¹ * x * y) * (T.rep i).character g⁻¹ =
      (Fintype.card G : k) *
        (((Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g)).card : k) /
          (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g} : k)) := by
    simp_rw [column_orthogonality T]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrhs] at hmul
  exact mul_left_cancel₀ hGne hmul

open scoped Classical in
/-- **Main Theorem Part (A) (MathOverflow 267199)**:
For fixed `x, g : G`, `g` is conjugate to `[x, y] = x⁻¹ * y⁻¹ * x * y` for some `y : G`
if and only if `∑ i, χ_i(x) * χ_i(x⁻¹) * χ_i(g⁻¹) / χ_i(1) ≠ 0`. -/
theorem partA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : CompleteIrr k G ι) (x g : G) :
    (∃ y : G, IsConj (x⁻¹ * y⁻¹ * x * y) g) ↔
      ∑ i : ι, (T.rep i).character x * (T.rep i).character x⁻¹ * (T.rep i).character g⁻¹ /
        (T.rep i).character 1 ≠ 0 := by
  rw [frobenius_partA_formula T x g]
  have hCne : (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g} : k) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have : Nonempty {y : G // ConjClasses.mk y = ConjClasses.mk g} := ⟨⟨g, rfl⟩⟩
    exact Fintype.card_ne_zero
  rw [div_ne_zero_iff]
  simp only [Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]
  have hCnat : Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g} ≠ 0 :=
    Nat.cast_ne_zero.mp hCne
  simp [hCnat]

open scoped Classical in
/-- **Main Theorem Part (B) (MathOverflow 267199, Frobenius 1896)**:
An element `g : G` is a commutator (`∃ x y : G, x⁻¹ * y⁻¹ * x * y = g`) if and only if
`∑ i : ι, (T.rep i).character g / (T.rep i).character 1 ≠ 0`. -/
theorem partB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : CompleteIrr k G ι) (g : G) :
    (∃ x y : G, x⁻¹ * y⁻¹ * x * y = g) ↔
      ∑ i : ι, (T.rep i).character g / (T.rep i).character 1 ≠ 0 := by
  have : ∀ i, Simple (T.rep i) := T.simple
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hGne : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Sum frobenius_partA_formula for g⁻¹ over all x : G!
  have hsum : (Fintype.card G : k) * ∑ i : ι, (T.rep i).character g / (T.rep i).character 1 =
      ∑ x : G, ((Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card : k) /
        (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g⁻¹} : k) := by
    calc (Fintype.card G : k) * ∑ i : ι, (T.rep i).character g / (T.rep i).character 1
        = ∑ i : ι, (∑ x : G, (T.rep i).character x * (T.rep i).character x⁻¹) *
            (T.rep i).character (g⁻¹)⁻¹ / (T.rep i).character 1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnorm := (FDRep.simple_iff_char_is_norm_one (T.rep i)).mp (T.simple i)
          rw [Nat.card_eq_fintype_card] at hnorm
          rw [hnorm, inv_inv]
          ring
      _ = ∑ x : G, ∑ i : ι,
            (T.rep i).character x * (T.rep i).character x⁻¹ * (T.rep i).character (g⁻¹)⁻¹ /
              (T.rep i).character 1 := by
          simp_rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => frobenius_partA_formula T x g⁻¹
  have hCne : (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g⁻¹} : k) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have : Nonempty {y : G // ConjClasses.mk y = ConjClasses.mk g⁻¹} := ⟨⟨g⁻¹, rfl⟩⟩
    exact Fintype.card_ne_zero
  rw [← Finset.sum_div] at hsum
  have hsum_nat : (Fintype.card G : k) * ∑ i : ι, (T.rep i).character g / (T.rep i).character 1 =
      ((∑ x : G, (Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card : ℕ) : k) /
        (Fintype.card {y : G // ConjClasses.mk y = ConjClasses.mk g⁻¹} : k) := by
    rw [hsum, Nat.cast_sum]
  have hiff_rhs : ∑ i : ι, (T.rep i).character g / (T.rep i).character 1 ≠ 0 ↔
      ∃ x y : G, IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹ := by
    constructor
    · intro hne
      have hprod : (Fintype.card G : k) *
          ∑ i : ι, (T.rep i).character g / (T.rep i).character 1 ≠ 0 := mul_ne_zero hGne hne
      rw [hsum_nat, div_ne_zero_iff] at hprod
      have hnat : (∑ x : G, (Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card) ≠ 0 :=
        Nat.cast_ne_zero.mp hprod.1
      obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnat
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hxne)
      exact ⟨x, y, (Finset.mem_filter.mp hy).2⟩
    · rintro ⟨x, y, hxy⟩ hzero
      rw [hzero, mul_zero] at hsum_nat
      have hnum0 : ((∑ x : G, (Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card : ℕ) : k) = 0 :=
        (div_eq_zero_iff.mp hsum_nat.symm).resolve_right hCne
      have hnat0 : ∑ x : G, (Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card = 0 :=
        Nat.cast_eq_zero.mp hnum0
      have hx0 : (Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹)).card = 0 :=
        (Finset.sum_eq_zero_iff.mp hnat0) x (Finset.mem_univ x)
      have hmem : y ∈ Finset.univ.filter (fun y : G => IsConj (x⁻¹ * y⁻¹ * x * y) g⁻¹) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
      exact absurd (Finset.card_pos.mpr ⟨y, hmem⟩) (by omega)
  rw [hiff_rhs]
  -- Finally: g is a commutator iff g⁻¹ is conjugate to a commutator!
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨y, x, ?_⟩
    have : (x⁻¹ * y⁻¹ * x * y)⁻¹ = y⁻¹ * x⁻¹ * y * x := by group
    rw [this]
  · rintro ⟨x, y, ⟨u, hu⟩⟩
    let u' : G := (u : G)
    have h1 : u' * (x⁻¹ * y⁻¹ * x * y) * u'⁻¹ = g⁻¹ := by
      change (u : G) * (x⁻¹ * y⁻¹ * x * y) * (u : G)⁻¹ = g⁻¹
      rw [hu.eq]; group
    refine ⟨u' * y * u'⁻¹, u' * x * u'⁻¹, ?_⟩
    calc (u' * y * u'⁻¹)⁻¹ * (u' * x * u'⁻¹)⁻¹ * (u' * y * u'⁻¹) * (u' * x * u'⁻¹)
        = (u' * (x⁻¹ * y⁻¹ * x * y) * u'⁻¹)⁻¹ := by group
      _ = (g⁻¹)⁻¹ := by rw [h1]
      _ = g := inv_inv g

end AlgebraicallyClosedCharZero

end LtsSprint.MO267199

#print axioms LtsSprint.MO267199.sum_char_commutator
#print axioms LtsSprint.MO267199.column_orthogonality
#print axioms LtsSprint.MO267199.partA
#print axioms LtsSprint.MO267199.partB
