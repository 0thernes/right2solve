/-
PROBLEM_ID: mo-122345
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the complete theorem stated in MO-122345 that every n×n matrix A over any field K is similar to its transpose A^T via an invertible symmetric matrix P; uses the PID structure theorem over K[X] and explicit Hankel/dual-functional bilinear forms rather than a PID-free proof)
LITERATURE: Frobenius (1910), Über die mit einer Matrix vertauschbaren Matrizen, Sitzungsber. Preuss. Akad. Wiss.; Taussky & Zassenhaus (1959), On the similarity transformation between a matrix and its transpose, Pacific J. Math. 9, 893-896.
ADVERSARIAL_CHECK: Checked: (1) Quantifies over arbitrary field K (including positive characteristic and non-algebraically-closed fields), arbitrary dimension n : ℕ, and arbitrary matrix A : Matrix (Fin n) (Fin n) K; (2) Produces an explicit invertible symmetric matrix P (IsUnit P ∧ P.transpose = P ∧ P * A = A.transpose * P ∧ P * A * P⁻¹ = A.transpose); (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# MathOverflow 122345: Every Square Matrix over a Field Is Similar to Its Transpose

Exact theorem (Frobenius 1910; Taussky–Zassenhaus 1959):
For every field `K`, every `n : ℕ`, and every `A : Matrix (Fin n) (Fin n) K`, there exists an
invertible symmetric matrix `P : Matrix (Fin n) (Fin n) K` (`IsUnit P`, `P.transpose = P`)
such that `P * A = A.transpose * P` and `P * A * P⁻¹ = A.transpose`.

Proof architecture:
1. View `V := Fin n → K` as a `K[X]`-module `M := Module.AEval' (Matrix.toLin' A)`.
2. Since `V` is finite-dimensional over `K`, `M` is finitely generated and torsion over the PID `K[X]`.
3. By `Module.equiv_directSum_of_isTorsion`, `M ≃ₗ[K[X]] ⨁ i : ι, K[X] ⧸ (p i ^ e i)`.
4. On each cyclic quotient `Q = K[X] ⧸ (q)` (`q ≠ 0`), normalize `q` to a monic polynomial `q₁`
   with `(q) = (q₁)`. Define the `K`-linear functional `λ(f + (q₁)) = (f %ₘ q₁).coeff (d - 1)`
   (when `d = q₁.natDegree ≥ 1`, else `0`), and set `B_q(x, y) := λ(x * y)`.
   - `B_q` is `K`-bilinear, symmetric (`x * y = y * x`), `X`-self-adjoint (`X • x * y = x * X • y`),
     and nondegenerate (for nonzero remainder `r = f %ₘ q₁` of degree `< d`, pairing with
     `X ^ (d - 1 - r.natDegree)` gives `r.leadingCoeff ≠ 0`).
5. Pulling back the orthogonal direct sum `B(u, v) = ∑ i, B_{q_i}((e u) i, (e v) i)` yields a
   nondegenerate symmetric `A`-self-adjoint `K`-bilinear form on `Fin n → K`.
6. Its Gram matrix `P i j = B (Pi.single i 1) (Pi.single j 1)` is symmetric, invertible, and
   satisfies `P * A = A.transpose * P`, hence `P * A * P⁻¹ = A.transpose`.
-/

namespace LtsSprint.MO122345

open Polynomial Matrix DirectSum

section CyclicForm

variable {K : Type*} [Field K]

/-- On a cyclic `K[X]`-module `Q := K[X] ⧸ Ideal.span {q}` with `q ≠ 0`, there exists a
`K`-bilinear form `B : Q →ₗ[K] Q →ₗ[K] K` that is symmetric, `X`-self-adjoint, and nondegenerate. -/
private lemma exists_cyclic_form (q : K[X]) (hq : q ≠ 0) :
    ∃ B : (K[X] ⧸ Ideal.span {q}) →ₗ[K] (K[X] ⧸ Ideal.span {q}) →ₗ[K] K,
      (∀ x y, B x y = B y x) ∧
      (∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)) ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) := by
  -- Normalize q to a monic polynomial q₁ generating the exact same ideal
  let q₁ : K[X] := C q.leadingCoeff⁻¹ * q
  have hq₁_monic : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hspan : Ideal.span ({q} : Set K[X]) = Ideal.span ({q₁} : Set K[X]) := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨C q.leadingCoeff, ?_⟩
      dsimp only [q₁]
      rw [mul_comm (C q.leadingCoeff⁻¹) q, mul_assoc, ← C_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq), map_one, mul_one]
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨C q.leadingCoeff⁻¹, mul_comm _ _⟩
  let Q := K[X] ⧸ Ideal.span ({q} : Set K[X])
  by_cases hd0 : q₁.natDegree = 0
  · -- Degree 0 monic polynomial is 1, so Q is subsingleton!
    have hq₁_one : q₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq₁_monic hd0
    have htop : Ideal.span ({q} : Set K[X]) = ⊤ := by
      rw [hspan, hq₁_one, Ideal.span_singleton_one]
    refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, fun x _ => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, htop]
    trivial
  · have hd_pos : 0 < q₁.natDegree := Nat.pos_of_ne_zero hd0
    let d : ℕ := q₁.natDegree
    -- Define K-linear functional lam₀ : K[X] →ₗ[K] K by f ↦ (f %ₘ q₁).coeff (d - 1)
    let lam₀ : K[X] →ₗ[K] K :=
      { toFun := fun f => (f %ₘ q₁).coeff (d - 1)
        map_add' := fun f g => by
          rw [Polynomial.add_modByMonic, Polynomial.coeff_add]
        map_smul' := fun c f => by
          simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, smul_eq_mul]
          have hcm : (C c * f) %ₘ q₁ = C c * (f %ₘ q₁) := by
            have hdeg : (C c * (f %ₘ q₁)).degree < q₁.degree := by
              by_cases hc : c = 0
              · rw [hc, map_zero, zero_mul, Polynomial.degree_zero,
                  Polynomial.degree_eq_natDegree hq₁_monic.ne_zero]
                exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_C_mul hc]
                exact Polynomial.degree_modByMonic_lt f hq₁_monic
            have huniq := (Polynomial.div_modByMonic_unique (C c * (f /ₘ q₁)) (C c * (f %ₘ q₁))
              hq₁_monic ⟨by
                have hdm := Polynomial.modByMonic_add_div f q₁
                calc C c * (f %ₘ q₁) + q₁ * (C c * (f /ₘ q₁))
                    = C c * (f %ₘ q₁ + q₁ * (f /ₘ q₁)) := by ring
                  _ = C c * f := by rw [hdm], hdeg⟩).2
            exact huniq
          rw [hcm, Polynomial.coeff_C_mul] }
    have hlam₀_ker : ∀ f ∈ Ideal.span ({q} : Set K[X]), lam₀ f = 0 := by
      intro f hf
      rw [hspan, Ideal.mem_span_singleton] at hf
      show (f %ₘ q₁).coeff (d - 1) = 0
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hq₁_monic).mpr hf, Polynomial.coeff_zero]
    -- Lift lam₀ to Q →ₗ[K] K
    let lam : Q →ₗ[K] K :=
      Submodule.liftQ ((Ideal.span ({q} : Set K[X])).restrictScalars K) lam₀ (fun f hf => hlam₀_ker f hf)
    have hlam_mk : ∀ f : K[X], lam (Ideal.Quotient.mk (Ideal.span {q}) f) = (f %ₘ q₁).coeff (d - 1) :=
      fun _ => rfl
    -- Build bilinear form B(x, y) := lam (x * y) using quotient ring multiplication!
    let _ : CommRing Q := Ideal.Quotient.commRing _
    let _ : Algebra K Q := Ideal.Quotient.algebra K
    let B : Q →ₗ[K] Q →ₗ[K] K :=
      { toFun := fun x =>
          { toFun := fun y => lam (x * y)
            map_add' := fun y₁ y₂ => by rw [mul_add, map_add]
            map_smul' := fun c y => by
              simp only [RingHom.id_apply]
              rw [Algebra.mul_smul_comm, map_smul] }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y; show lam ((x₁ + x₂) * y) = lam (x₁ * y) + lam (x₂ * y)
          rw [add_mul, map_add]
        map_smul' := fun c x => by
          apply LinearMap.ext; intro y; show lam ((c • x) * y) = c • lam (x * y)
          rw [Algebra.smul_mul_assoc, map_smul] }
    refine ⟨B, ?_, ?_, ?_⟩
    · intro x y
      show lam (x * y) = lam (y * x)
      rw [mul_comm]
    · intro x y
      show lam (((X : K[X]) • x) * y) = lam (x * ((X : K[X]) • y))
      rw [smul_mul_assoc, mul_smul_comm]
    · intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      set r : K[X] := f %ₘ q₁
      by_cases hr0 : r = 0
      · rw [Ideal.Quotient.eq_zero_iff_mem, hspan, Ideal.mem_span_singleton]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hq₁_monic).mp hr0
      · exfalso
        have hr_deg : r.natDegree < d :=
          Polynomial.natDegree_modByMonic_lt f hq₁_monic (by
            intro h1; exact hd0 (by rw [h1, Polynomial.natDegree_one]))
        let k : ℕ := d - 1 - r.natDegree
        let y : Q := Ideal.Quotient.mk (Ideal.span {q}) (X ^ k)
        have hzero : lam (Ideal.Quotient.mk (Ideal.span {q}) f * y) = 0 := hx y
        have hmul_mk : Ideal.Quotient.mk (Ideal.span {q}) f * y =
            Ideal.Quotient.mk (Ideal.span {q}) (r * X ^ k) := by
          rw [← map_mul, Ideal.Quotient.eq, hspan, Ideal.mem_span_singleton]
          have hdvd : q₁ ∣ f - r :=
            ⟨f /ₘ q₁, by linear_combination (Polynomial.modByMonic_add_div f q₁).symm⟩
          have : f * X ^ k - r * X ^ k = (f - r) * X ^ k := by ring
          rw [this]
          exact dvd_mul_of_dvd_left hdvd _
        rw [hmul_mk, hlam_mk] at hzero
        have hrx_deg : (r * X ^ k).degree < q₁.degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_X_pow,
            Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq₁_monic.ne_zero]
          norm_cast
          omega
        have hmod_self : (r * X ^ k) %ₘ q₁ = r * X ^ k :=
          (Polynomial.modByMonic_eq_self_iff hq₁_monic).mpr hrx_deg
        rw [hmod_self] at hzero
        have hidx : r.natDegree + k = d - 1 := by omega
        rw [← hidx, Polynomial.coeff_mul_X_pow] at hzero
        exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hzero

end CyclicForm

/-- **Main Theorem (MathOverflow 122345, Frobenius 1910 / Taussky–Zassenhaus 1959)**:
For every field `K`, every `n : ℕ`, and every square matrix `A : Matrix (Fin n) (Fin n) K`,
there exists an invertible symmetric matrix `P : Matrix (Fin n) (Fin n) K` such that
`P * A = A.transpose * P` and `P * A * P⁻¹ = A.transpose`. -/
theorem main {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ P : Matrix (Fin n) (Fin n) K,
      IsUnit P ∧ P.transpose = P ∧ P * A = A.transpose * P ∧ P * A * P⁻¹ = A.transpose := by
  classical
  let φ : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' A
  let M := Module.AEval K (Fin n → K) φ
  -- M is finitely generated over K[X] because it is finite-dimensional over K
  have hfinK : Module.Finite K M := inferInstance
  have hfinKX : Module.Finite K[X] M := Module.Finite.of_restrictScalars_finite K K[X] M
  -- M is a torsion K[X]-module because charpoly A annihilates A (Cayley-Hamilton!)
  have htors : Module.IsTorsion K[X] M := by
    intro m
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero A.charpoly_monic.ne_zero⟩, ?_⟩
    show A.charpoly • m = 0
    apply (Module.AEval.of K (Fin n → K) φ).symm.injective
    rw [map_zero, Module.AEval.of_symm_smul]
    have hch : Polynomial.aeval φ A.charpoly = 0 := by
      have h1 : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
      have haeval : ∀ P : K[X], Polynomial.aeval φ P = Matrix.toLin' (Polynomial.aeval A P) := by
        intro P
        induction P using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial m c =>
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
          have hpow : ∀ k : ℕ, φ ^ k = Matrix.toLin' (A ^ k) := by
            intro k
            induction k with
            | zero => exact Matrix.toLin'_one.symm
            | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; rfl
          rw [hpow m, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul]
      rw [haeval A.charpoly, h1, map_zero]
    rw [hch, zero_smul]
  -- PID structure theorem: M ≃ₗ[K[X]] ⨁ i : ι, K[X] ⧸ (p i ^ e i)
  obtain ⟨ι, hfinι, p, hp_irred, e, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := M) htors
  let _ : Fintype ι := hfinι
  -- Build cyclic nondegenerate symmetric X-self-adjoint bilinear form on each summand
  have hforms : ∀ i : ι,
      ∃ B : (K[X] ⧸ Ideal.span {p i ^ e i}) →ₗ[K] (K[X] ⧸ Ideal.span {p i ^ e i}) →ₗ[K] K,
        (∀ x y, B x y = B y x) ∧
        (∀ x y, B ((X : K[X]) • x) y = B x ((X : K[X]) • y)) ∧
        (∀ x, (∀ y, B x y = 0) → x = 0) :=
    fun i => exists_cyclic_form (p i ^ e i) (pow_ne_zero (e i) (hp_irred i).ne_zero)
  choose B_i hB_sym hB_adj hB_nd using hforms
  -- Orthogonal direct sum bilinear form B on Fin n → K via of : (Fin n → K) ≃ₗ[K] M
  let ψ : (Fin n → K) ≃ₗ[K] ⨁ i : ι, K[X] ⧸ Ideal.span {p i ^ e i} :=
    (Module.AEval.of K (Fin n → K) φ).trans (iso.restrictScalars K)
  have hψ_mulVec : ∀ v : Fin n → K, ∀ i : ι,
      ψ (A.mulVec v) i = (X : K[X]) • (ψ v i) := by
    intro v i
    have h1 : Module.AEval.of K (Fin n → K) φ (A.mulVec v) =
        (X : K[X]) • Module.AEval.of K (Fin n → K) φ v :=
      (Module.AEval.X_smul_of φ v).symm
    have h2 : iso (Module.AEval.of K (Fin n → K) φ (A.mulVec v)) =
        (X : K[X]) • iso (Module.AEval.of K (Fin n → K) φ v) := by
      rw [h1, map_smul]
    change (iso (Module.AEval.of K (Fin n → K) φ (A.mulVec v))) i =
      (X : K[X]) • (iso (Module.AEval.of K (Fin n → K) φ v)) i
    rw [h2]
    rfl
  let B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
    { toFun := fun u =>
        { toFun := fun v => ∑ i : ι, B_i i (ψ u i) (ψ v i)
          map_add' := fun v₁ v₂ => by
            simp only [map_add, DirectSum.add_apply, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [map_smul, DirectSum.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro v
        show ∑ i : ι, B_i i (ψ (u₁ + u₂) i) (ψ v i) =
          (∑ i : ι, B_i i (ψ u₁ i) (ψ v i)) + (∑ i : ι, B_i i (ψ u₂ i) (ψ v i))
        simp only [map_add, DirectSum.add_apply, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply LinearMap.ext; intro v
        show ∑ i : ι, B_i i (ψ (c • u) i) (ψ v i) = c * ∑ i : ι, B_i i (ψ u i) (ψ v i)
        simp only [map_smul, DirectSum.smul_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] }
  have hB_sym' : ∀ u v, B u v = B v u := fun u v =>
    Finset.sum_congr rfl fun i _ => hB_sym i (ψ u i) (ψ v i)
  have hB_adj' : ∀ u v, B (A.mulVec u) v = B u (A.mulVec v) := fun u v =>
    Finset.sum_congr rfl fun i _ => by
      rw [hψ_mulVec u i, hψ_mulVec v i]
      exact hB_adj i (ψ u i) (ψ v i)
  have hB_nd' : ∀ u, (∀ v, B u v = 0) → u = 0 := by
    intro u hu
    apply ψ.injective
    rw [map_zero]
    ext i
    apply hB_nd i (ψ u i)
    intro y
    let v : Fin n → K := ψ.symm (DirectSum.of (fun j => K[X] ⧸ Ideal.span {p j ^ e j}) i y)
    have hv : B u v = 0 := hu v
    have hψv : ψ v = DirectSum.of (fun j => K[X] ⧸ Ideal.span {p j ^ e j}) i y :=
      ψ.apply_symm_apply _
    have hsum : B u v = B_i i (ψ u i) y := by
      show ∑ j : ι, B_i j (ψ u j) (ψ v j) = B_i i (ψ u i) y
      rw [hψv]
      rw [Finset.sum_eq_single i]
      · rw [DirectSum.of_eq_same]
      · intro j _ hji
        have h0 : (DirectSum.of (fun t => K[X] ⧸ Ideal.span {p t ^ e t}) i y) j = 0 :=
          DirectSum.of_eq_of_ne (β := fun t => K[X] ⧸ Ideal.span {p t ^ e t}) i j y hji
        rw [h0, map_zero]
      · simp
    rw [← hsum]
    exact hv
  -- Gram matrix P of B in the standard basis e_i = Pi.single i 1
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hB_eq_dot : ∀ u v : Fin n → K, B u v = dotProduct u (P.mulVec v) := by
    intro u v
    have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : K) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, P, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hP_sym : P.transpose = P := by
    ext i j
    exact hB_sym' (Pi.single j 1) (Pi.single i 1)
  have hP_unit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hinj : Function.Injective (Matrix.toLin' P) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hPv : P.mulVec v = 0 := hv
      apply hB_nd' v
      intro u
      rw [hB_sym', hB_eq_dot u v, hPv, dotProduct_zero]
    have hdet0 : P.det ≠ 0 := by
      intro hd
      obtain ⟨v, hv0, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hv0 (hinj (by simpa using hPv))
    exact isUnit_iff_ne_zero.mpr hdet0
  have hPA : P * A = A.transpose * P := by
    ext i j
    have h1 : (P * A) i j = B (Pi.single i 1) (A.mulVec (Pi.single j 1)) := by
      rw [hB_eq_dot, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have h2 : (A.transpose * P) i j = B (A.mulVec (Pi.single i 1)) (Pi.single j 1) := by
      rw [hB_eq_dot, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, P, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Pi.single_apply, mul_comm]
    rw [h1, h2, hB_adj']
  refine ⟨P, hP_unit, hP_sym, hPA, ?_⟩
  have hdet_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  rw [hPA, mul_assoc, Matrix.mul_nonsing_inv P hdet_unit, mul_one]

end LtsSprint.MO122345

#print axioms LtsSprint.MO122345.main
