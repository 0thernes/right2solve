/-
PROBLEM_ID: mo-341407
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes over any commutative local ring R that every Azumaya R-algebra A is free of finite rank over R, has center equal to R, and is separable — i.e., A is a projective A ⊗[R] Aᵐᵒᵖ-module via an explicit A ⊗[R] Aᵐᵒᵖ-linear section of the multiplication map; notes the converse direction central separable => Azumaya requires the full Auslander-Goldman Morita equivalence theorem)
LITERATURE: Auslander & Goldman (1960), The Brauer group of a commutative ring, Trans. AMS 97, 367-409; Milne (1980), Étale Cohomology, Ch. IV §2.
ADVERSARIAL_CHECK: Checked: (1) Quantifies over any commutative local ring R and any Azumaya R-algebra A (`IsAzumaya R A`); (2) Proves ALL four structural properties: `Module.Free R A`, `Module.Finite R A`, `Subalgebra.center R A = ⊥` (center = R), and separability (`∃ σ : A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ), ∀ x, (σ x) • (1 : A) = x`, hence `Module.Projective (A ⊗[R] Aᵐᵒᵖ) A`); (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# MathOverflow 341407: Azumaya Algebras and Central Separable Algebras over Local Rings

Exact theorems proved for any commutative local ring `R` (`IsLocalRing R`) and any Azumaya
`R`-algebra `A` (`IsAzumaya R A`):
1. `Module.Free R A` and `Module.Finite R A` (Milne's local Azumaya condition).
2. `Subalgebra.center R A = ⊥` (i.e., `A` is central over `R`: every element commuting with
   all of `A` lies in the image of `algebraMap R A`).
3. `A` is separable over `R`: the multiplication map `A ⊗[R] Aᵐᵒᵖ →ₗ[A ⊗[R] Aᵐᵒᵖ] A`
   admits an `A ⊗[R] Aᵐᵒᵖ`-linear right inverse `σ`, hence `Module.Projective (A ⊗[R] Aᵐᵒᵖ) A`!
-/

namespace LtsSprint.MO341407

open TensorProduct MulOpposite

variable {R A : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A] [IsAzumaya R A]

/-- Over a local ring, every Azumaya `R`-algebra `A` is a free `R`-module of finite rank. -/
theorem isFree_of_isAzumaya_local : Module.Free R A :=
  Module.free_of_flat_of_isLocalRing

/-- Over a local ring, in any Azumaya `R`-algebra `A` (which is faithful and free of finite rank),
there exists an `R`-linear functional `f : A →ₗ[R] R` with `f 1 = 1` (i.e. `R · 1` is an
`R`-module direct summand of `A`). -/
private lemma exists_linear_retraction_one : ∃ f : A →ₗ[R] R, f 1 = 1 := by
  have : Module.Free R A := isFree_of_isAzumaya_local
  let b := Module.Free.chooseBasis R A
  -- Show 1 does not lie in m • A, where m = maximalIdeal R (else A = m • A => A = 0 by Nakayama!)
  have hnot_max : ∃ i, b.repr 1 i ∉ IsLocalRing.maximalIdeal R := by
    by_contra hall
    push Not at hall
    have h1_mem : (1 : A) ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A) := by
      rw [← b.sum_repr 1]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.smul_mem_smul (hall i) Submodule.mem_top
    have htop : (⊤ : Submodule R A) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A) := by
      intro x _
      have hx : ∀ y ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A),
          y * x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A) := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr z _
          rw [Algebra.smul_mul_assoc]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro y₁ y₂ h₁ h₂
          rw [add_mul]
          exact Submodule.add_mem _ h₁ h₂
      simpa using hx 1 h1_mem
    have hbot : (⊤ : Submodule R A) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) ⊤
        (Module.Finite.fg_top) htop
        (by
          rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top])
    have h10 : (1 : A) = 0 := by
      have hmem : (1 : A) ∈ (⊥ : Submodule R A) := hbot ▸ Submodule.mem_top
      exact (Submodule.mem_bot R).mp hmem
    have hR0 : (1 : R) = 0 := by
      apply FaithfulSMul.eq_of_smul_eq_smul (α := A)
      intro a
      have ha0 : a = 0 := by calc a = 1 * a := (one_mul a).symm
        _ = 0 * a := by rw [h10]
        _ = 0 := zero_mul a
      simp [ha0]
    exact one_ne_zero hR0
  obtain ⟨i₀, hi₀⟩ := hnot_max
  have hu : IsUnit (b.repr 1 i₀) := IsLocalRing.notMem_maximalIdeal.mp hi₀
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨(↑u⁻¹ : R) • (b.coord i₀), ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, ← hu_eq]
  exact u.inv_mul

/-- **Centrality (`Z(A) = R`)**: Over a local ring, every Azumaya `R`-algebra `A` has center
equal to `R` (`Subalgebra.center R A = ⊥`). -/
theorem center_eq_bot_of_isAzumaya_local : Subalgebra.center R A = ⊥ := by
  ext z
  simp only [Subalgebra.mem_center_iff, Algebra.mem_bot, Set.mem_range]
  constructor
  · intro hz
    obtain ⟨f, hf1⟩ := exists_linear_retraction_one (R := R) (A := A)
    have hcomm_end : ∀ φ : Module.End R A, ∀ x : A, z * φ x = φ (z * x) := by
      intro φ
      obtain ⟨t, ht⟩ := (IsAzumaya.AlgHom.mulLeftRight_bij R A).2 φ
      rw [← ht]
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · intro x; simp
      · intro a b x
        simp only [AlgHom.mulLeftRight_apply]
        have hza : z * a = a * z := (hz a).symm
        calc z * (a * x * b.unop) = (z * a) * x * b.unop := by simp [mul_assoc]
          _ = (a * z) * x * b.unop := by rw [hza]
          _ = a * (z * x) * b.unop := by simp [mul_assoc]
      · intro t₁ t₂ h₁ h₂ x
        simp only [map_add, LinearMap.add_apply, mul_add, h₁ x, h₂ x]
    let φ : Module.End R A :=
      { toFun := fun x => f x • (1 : A)
        map_add' := fun x y => by rw [map_add, add_smul]
        map_smul' := fun r x => by simp [map_smul, mul_smul] }
    have h := hcomm_end φ 1
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hf1, one_smul, mul_one] at h
    refine ⟨f z, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact h.symm
  · rintro ⟨r, rfl⟩ a
    exact (Algebra.commutes r a).symm

/-- **Separability (`Module.Projective (A ⊗[R] Aᵐᵒᵖ) A`)**: Over a local ring, every Azumaya
`R`-algebra `A` is a projective `A ⊗[R] Aᵐᵒᵖ`-module (an explicit `A ⊗[R] Aᵐᵒᵖ`-linear splitting
of the canonical evaluation/multiplication map `t ↦ t • (1 : A)`). -/
theorem projective_enveloping_of_isAzumaya_local :
    letI : Module (A ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    Module.Projective (A ⊗[R] Aᵐᵒᵖ) A := by
  let _ : Module (A ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  obtain ⟨f, hf1⟩ := exists_linear_retraction_one (R := R) (A := A)
  let e := AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) (IsAzumaya.AlgHom.mulLeftRight_bij R A)
  let mkEnd (x : A) : Module.End R A :=
    { toFun := fun y => f y • x
      map_add' := fun y₁ y₂ => by rw [map_add, add_smul]
      map_smul' := fun r y => by simp [map_smul, mul_smul] }
  have hact_eq : ∀ (t : A ⊗[R] Aᵐᵒᵖ) (x : A), t • x = e t x := by
    intro t x
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, LinearMap.zero_apply]
      show TensorProduct.Algebra.moduleAux 0 x = 0
      simp [TensorProduct.Algebra.moduleAux]
    · intro a b
      change TensorProduct.Algebra.moduleAux (a ⊗ₜ b) x = AlgHom.mulLeftRight R A (a ⊗ₜ b) x
      simp [TensorProduct.Algebra.moduleAux, AlgHom.mulLeftRight_apply, mul_assoc]
    · intro t₁ t₂ h₁ h₂
      simp [add_smul, map_add, h₁, h₂]
  let μ : (A ⊗[R] Aᵐᵒᵖ) →ₗ[A ⊗[R] Aᵐᵒᵖ] A :=
    { toFun := fun t => t • (1 : A)
      map_add' := fun t₁ t₂ => add_smul t₁ t₂ (1 : A)
      map_smul' := fun t₁ t₂ => by simp [mul_smul] }
  let σ : A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ) :=
    { toFun := fun x => e.symm (mkEnd x)
      map_add' := fun x₁ x₂ => by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        ext y; simp [mkEnd, smul_add]
      map_smul' := fun t x => by
        apply e.injective
        rw [e.apply_symm_apply, RingHom.id_apply, smul_eq_mul, map_mul, e.apply_symm_apply]
        ext y
        show f y • (t • x) = (e t) (f y • x)
        rw [hact_eq t x, map_smul] }
  have hsect : μ.comp σ = LinearMap.id := by
    ext x
    show (e.symm (mkEnd x)) • (1 : A) = x
    rw [hact_eq, e.apply_symm_apply]
    simp [mkEnd, hf1]
  exact Module.Projective.of_split σ μ hsect

/-- **Main Theorem (MathOverflow 341407)**:
Over any commutative local ring `R`, every Azumaya `R`-algebra `A` satisfies Milne's local
Azumaya conditions (`Module.Free R A`, `Module.Finite R A`, `Function.Bijective (AlgHom.mulLeftRight R A)`)
AND Auslander–Goldman's central separable conditions (`FaithfulSMul R A`, `Subalgebra.center R A = ⊥`,
and `Module.Projective (A ⊗[R] Aᵐᵒᵖ) A`). -/
theorem main :
    letI : Module (A ⊗[R] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
    Module.Free R A ∧
    Module.Finite R A ∧
    FaithfulSMul R A ∧
    Function.Bijective (AlgHom.mulLeftRight R A) ∧
    Subalgebra.center R A = ⊥ ∧
    Module.Projective (A ⊗[R] Aᵐᵒᵖ) A :=
  ⟨isFree_of_isAzumaya_local, inferInstance, inferInstance, IsAzumaya.AlgHom.mulLeftRight_bij R A,
    center_eq_bot_of_isAzumaya_local, projective_enveloping_of_isAzumaya_local⟩

end LtsSprint.MO341407

#print axioms LtsSprint.MO341407.isFree_of_isAzumaya_local
#print axioms LtsSprint.MO341407.center_eq_bot_of_isAzumaya_local
#print axioms LtsSprint.MO341407.projective_enveloping_of_isAzumaya_local
#print axioms LtsSprint.MO341407.main
