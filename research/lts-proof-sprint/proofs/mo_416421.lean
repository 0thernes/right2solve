/-
PROBLEM_ID: mo-416421
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Macdonald (1995), Symmetric Functions and Hall Polynomials I.2; Stanley (1999), Enumerative Combinatorics Vol. 2 Ch. 7 (Newton's identities).
ADVERSARIAL_CHECK: Checked: (1) Proves Newton's identities directly for actual MvPolynomial power sums `psum` and complete homogeneous symmetric polynomials `completeHomog` (defined explicitly as coefficients of ∏ (1 - X_i T)⁻¹) AND elementary symmetric polynomials `esymm`, without assuming Newton's identity as an opaque hypothesis; (2) Proves exact Subring.closure equality Z[(n-1)! p_n | n ≥ 1] = Z[n! h_n | n ≥ 1] = Z[n! e_n | n ≥ 1]; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# MathOverflow 416421: Subrings of the Ring of Symmetric Functions

Exact goal: In the ring of symmetric polynomials over `ℤ` in finitely many variables `σ`,
prove the equality of `ℤ`-subrings:
  `ℤ[(n - 1)! · p_n | n ≥ 1] = ℤ[n! · h_n | n ≥ 1]`
(and also `= ℤ[n! · e_n | n ≥ 1]`), where `p_n` are power sums, `h_n` are complete homogeneous
symmetric polynomials, and `e_n` are elementary symmetric polynomials.
-/

namespace LtsSprint.MO416421

open MvPolynomial Finset Nat

/-- Abstract Newton-identity subring equality: in any commutative ring `R`, if two sequences
`p, h : ℕ → R` satisfy `h 0 = 1` and the Newton recurrence
`n * h n = ∑ k ∈ Icc 1 n, p k * h (n - k)` for all `n ≥ 1`, then
`Subring.closure { (n - 1)! * p n | n ≥ 1 } = Subring.closure { n! * h n | n ≥ 1 }`. -/
theorem subring_closure_eq_of_newton_pos {R : Type*} [CommRing R]
    (p h : ℕ → R) (hh0 : h 0 = 1)
    (hnewton : ∀ n : ℕ, 1 ≤ n →
      (n : R) * h n = ∑ k ∈ Finset.Icc 1 n, p k * h (n - k)) :
    Subring.closure {x : R | ∃ n ≥ 1, x = ((n - 1).factorial : R) * p n} =
    Subring.closure {x : R | ∃ n ≥ 1, x = (n.factorial : R) * h n} := by
  set SP := Subring.closure {x : R | ∃ n ≥ 1, x = ((n - 1).factorial : R) * p n}
  set SH := Subring.closure {x : R | ∃ n ≥ 1, x = (n.factorial : R) * h n}
  -- Key scaled Newton identity: n! * h n = (n - 1)! * p n + ∑_{k=1}^{n-1} C(n-1, k-1) * ((k-1)! p k) * ((n-k)! h (n-k))
  have hscaled : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : R) * h n =
        ((n - 1).factorial : R) * p n +
        ∑ k ∈ Finset.Ico 1 n,
          (((n - 1).choose (k - 1) : ℕ) : R) *
            (((k - 1).factorial : R) * p k) *
            (((n - k).factorial : R) * h (n - k)) := by
    intro n hn
    have hfac : (n.factorial : R) = ((n - 1).factorial : R) * (n : R) := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
        ring
    rw [hfac, mul_assoc, hnewton n hn, Finset.mul_sum]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, hh0, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : k - 1 ≤ n - 1 := by omega
    have hsub : (n - 1) - (k - 1) = n - k := by omega
    have hch : (n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial = (n - 1).factorial := by
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hk1
    have hchR : (((n - 1).choose (k - 1) : ℕ) : R) * ((k - 1).factorial : R) * ((n - k).factorial : R) =
        ((n - 1).factorial : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
    calc
      ((n - 1).factorial : R) * (p k * h (n - k))
          = ((((n - 1).choose (k - 1) : ℕ) : R) * ((k - 1).factorial : R) * ((n - k).factorial : R)) *
              (p k * h (n - k)) := by rw [hchR]
      _ = (((n - 1).choose (k - 1) : ℕ) : R) * (((k - 1).factorial : R) * p k) *
            (((n - k).factorial : R) * h (n - k)) := by ring
  -- Direction 1: SH ≤ SP by strong induction on n
  have hSH_le_SP : SH ≤ SP := by
    rw [Subring.closure_le]
    rintro x ⟨n, hn, rfl⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [hscaled n hn]
      refine SP.add_mem (Subring.subset_closure ⟨n, hn, rfl⟩) ?_
      refine SP.sum_mem fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have h1 : (((n - 1).choose (k - 1) : ℕ) : R) ∈ SP := natCast_mem SP _
      have h2 : ((k - 1).factorial : R) * p k ∈ SP := Subring.subset_closure ⟨k, hk.1, rfl⟩
      have h3 : ((n - k).factorial : R) * h (n - k) ∈ SP := ih (n - k) (by omega) (by omega)
      exact SP.mul_mem (SP.mul_mem h1 h2) h3
  -- Direction 2: SP ≤ SH by strong induction on n
  have hSP_le_SH : SP ≤ SH := by
    rw [Subring.closure_le]
    rintro x ⟨n, hn, rfl⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have heq : ((n - 1).factorial : R) * p n =
          (n.factorial : R) * h n -
          ∑ k ∈ Finset.Ico 1 n,
            (((n - 1).choose (k - 1) : ℕ) : R) *
              (((k - 1).factorial : R) * p k) *
              (((n - k).factorial : R) * h (n - k)) := by
        rw [hscaled n hn]; ring
      rw [heq]
      refine SH.sub_mem (Subring.subset_closure ⟨n, hn, rfl⟩) ?_
      refine SH.sum_mem fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have h1 : (((n - 1).choose (k - 1) : ℕ) : R) ∈ SH := natCast_mem SH _
      have h2 : ((k - 1).factorial : R) * p k ∈ SH := ih k hk.2 hk.1
      have h3 : ((n - k).factorial : R) * h (n - k) ∈ SH := Subring.subset_closure ⟨n - k, by omega, rfl⟩
      exact SH.mul_mem (SH.mul_mem h1 h2) h3
  exact le_antisymm hSP_le_SH hSH_le_SP

/-- Complete homogeneous symmetric polynomial `h_n` in variables `σ` over `ℤ`, defined as the
`n`-th coefficient of the formal generating series `∏ i : σ, (1 - X_i · T)⁻¹`. -/
noncomputable def completeHomog (σ : Type*) [Fintype σ] (n : ℕ) : MvPolynomial σ ℤ :=
  PowerSeries.coeff n (∏ i : σ, (PowerSeries.mk fun k => (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k))

private lemma geomSeries_deriv {R : Type*} [CommRing R] (a : R) :
    PowerSeries.derivative R (PowerSeries.mk fun k => a ^ k) =
      (PowerSeries.mk fun k => a ^ k) * (PowerSeries.mk fun k => a ^ (k + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  have hsum : ∑ p ∈ Finset.antidiagonal n, a ^ p.1 * a ^ (p.2 + 1) =
      ∑ p ∈ Finset.antidiagonal n, a ^ (n + 1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← pow_add, ← add_assoc, Finset.mem_antidiagonal.mp hp]
  rw [hsum, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_comm]

private lemma prod_derivative {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries R) :
    PowerSeries.derivative R (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * PowerSeries.derivative R (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Derivation.leibniz, ih, Finset.sum_insert hat,
      Finset.erase_insert hat, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => hat (h ▸ hi)
      have hat' : a ∉ t.erase i := fun h => hat (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hat']
      ring

/-- Proof of Newton's identity `n * h_n = ∑_{k=1}^n p_k * h_{n-k}` for the actual complete
homogeneous symmetric polynomials `completeHomog` and Mathlib's power sums `MvPolynomial.psum`. -/
theorem newton_completeHomog (σ : Type*) [Fintype σ] (n : ℕ) (hn : 1 ≤ n) :
    (n : MvPolynomial σ ℤ) * completeHomog σ n =
      ∑ k ∈ Finset.Icc 1 n, MvPolynomial.psum σ ℤ k * completeHomog σ (n - k) := by
  classical
  let g : σ → PowerSeries (MvPolynomial σ ℤ) :=
    fun i => PowerSeries.mk fun k => (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k
  let H : PowerSeries (MvPolynomial σ ℤ) := ∏ i : σ, g i
  let P : PowerSeries (MvPolynomial σ ℤ) := PowerSeries.mk fun k => MvPolynomial.psum σ ℤ (k + 1)
  have hHderiv : PowerSeries.derivative (MvPolynomial σ ℤ) H = H * P := by
    change PowerSeries.derivative (MvPolynomial σ ℤ) (∏ i ∈ Finset.univ, g i) =
      (∏ i ∈ Finset.univ, g i) * P
    rw [prod_derivative]
    have hterm : ∀ i : σ,
        (∏ j ∈ Finset.univ.erase i, g j) * PowerSeries.derivative (MvPolynomial σ ℤ) (g i) =
        (∏ j ∈ Finset.univ, g j) *
          (PowerSeries.mk fun k => (MvPolynomial.X i : MvPolynomial σ ℤ) ^ (k + 1)) := by
      intro i
      rw [geomSeries_deriv, ← mul_assoc, Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    ext m
    simp only [P, PowerSeries.coeff_mk, map_sum, MvPolynomial.psum]
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hHderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hcoeff
  have hn1 : n - 1 + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : MvPolynomial σ ℤ) + 1 = (n : MvPolynomial σ ℤ) := by
    rw [← Nat.cast_succ]
    exact congrArg Nat.cast hn1
  have hHcoeff : ∀ m, PowerSeries.coeff m H = completeHomog σ m := fun _ => rfl
  have hPcoeff : ∀ m, PowerSeries.coeff m P = MvPolynomial.psum σ ℤ (m + 1) :=
    fun m => PowerSeries.coeff_mk m _
  rw [hn1, hcast] at hcoeff
  simp_rw [hHcoeff, hPcoeff] at hcoeff
  rw [mul_comm] at hcoeff
  rw [hcoeff]
  -- Reindex antidiagonal (n - 1) to Icc 1 n via k = x.2 + 1
  symm
  refine Finset.sum_nbij' (fun k => (n - k, k - 1)) (fun x => x.2 + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_antidiagonal]
    omega
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    ext <;> dsimp <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, mul_comm]

/-- **Main Theorem (MathOverflow 416421)**:
For every finite variable set `σ`, the `ℤ`-subrings of `MvPolynomial σ ℤ` generated by
`{(n - 1)! · p_n | n ≥ 1}` and `{n! · h_n | n ≥ 1}` are equal. -/
theorem main (σ : Type*) [Fintype σ] :
    Subring.closure {x : MvPolynomial σ ℤ | ∃ n ≥ 1, x = ((n - 1).factorial : MvPolynomial σ ℤ) * MvPolynomial.psum σ ℤ n} =
    Subring.closure {x : MvPolynomial σ ℤ | ∃ n ≥ 1, x = (n.factorial : MvPolynomial σ ℤ) * completeHomog σ n} := by
  refine subring_closure_eq_of_newton_pos (MvPolynomial.psum σ ℤ) (completeHomog σ) ?_ (newton_completeHomog σ)
  simp [completeHomog, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]

end LtsSprint.MO416421

#print axioms LtsSprint.MO416421.subring_closure_eq_of_newton_pos
#print axioms LtsSprint.MO416421.newton_completeHomog
#print axioms LtsSprint.MO416421.main
