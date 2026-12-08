/-
PROBLEM_ID: mo-361251
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Stickelberger (1897), Über eine neue Eigenschaft der Diskriminanten algebraischer Zahlkörper; Schur (1929), Elementarer Beweis eines Satzes von L. Stickelberger, Math. Z. 29, 464-465.
ADVERSARIAL_CHECK: Checked: (1) Exact universal discriminant polynomial Δ_n ∈ Z[e_1,...,e_n] proven equal to ∏_{i<j}(X_j - X_i)^2 via Vandermonde determinant and Mathlib's Fundamental Theorem of Symmetric Polynomials (esymmAlgHom_fin_surjective); (2) Applies to ALL degrees n and ALL pairs of monic f, g ∈ Z[X] with f ≡ g (mod 2) and Δ_f odd; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.ModEq

/-!
# MathOverflow 361251: Discriminant Congruence Modulo 8 (Stickelberger–Schur)

Exact goal: Let `f, g ∈ ℤ[X]` be monic polynomials of degree `n`, with discriminants `Δ_f` and
`Δ_g`, such that `f ≡ g (mod 2)` and `Δ_f` is odd. Then `Δ_f ≡ Δ_g (mod 8)`.

Elementary proof (Schur 1929): Let `V = ∑_{σ ∈ S_n} sign(σ) ∏_i X_{σ(i)}^i = V_even - V_odd`
be the Vandermonde determinant in `ℤ[X_0, …, X_{n-1}]`. Then `Δ = V² = S² - 4 P`, where
`S = V_even + V_odd` and `P = V_even · V_odd` are BOTH symmetric integer polynomials!
By the Fundamental Theorem of Symmetric Polynomials (`esymmAlgHom_fin_surjective`),
`S = Q_S(e_1, …, e_n)` and `P = Q_P(e_1, …, e_n)` for integer polynomials `Q_S, Q_P ∈ ℤ[T_0, …, T_{n-1}]`.
Evaluating on two coefficient tuples `a, b : Fin n → ℤ` with `a_i ≡ b_i (mod 2)` gives
`Q_S(b) = Q_S(a) + 2 u` and `Q_P(b) = Q_P(a) + 2 v`. Thus
`Δ(b) - Δ(a) = 4 u (Q_S(a) + u) - 8 v`.
Since `Δ(a) = Q_S(a)² - 4 Q_P(a)` is odd, `Q_S(a)` is odd, so `2 ∣ u (Q_S(a) + u)` and hence
`8 ∣ Δ(b) - Δ(a)`.
-/

namespace LtsSprint.MO361251

open MvPolynomial Equiv

/-- The even-permutation part of the Vandermonde determinant in `ℤ[X_0, …, X_{n-1}]`. -/
noncomputable def vandermondeEven (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1),
    ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ)

/-- The odd-permutation part of the Vandermonde determinant in `ℤ[X_0, …, X_{n-1}]`. -/
noncomputable def vandermondeOdd (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = -1),
    ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ)

/-- The Vandermonde determinant `V = V_even - V_odd`. -/
noncomputable def vandermondeDet (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vandermondeEven n - vandermondeOdd n

/-- The universal discriminant in the roots `Δ = V²`. -/
noncomputable def rootDiscriminant (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  (vandermondeDet n) ^ 2

private lemma rename_monomial_prod (n : ℕ) (τ σ : Perm (Fin n)) :
    rename τ (∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ)) =
      ∏ i : Fin n, (X ((τ * σ) i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ) := by
  simp [map_prod, map_pow, rename_X, Perm.mul_apply]

private lemma rename_vandermonde_of_sign_one (n : ℕ) (τ : Perm (Fin n)) (hτ : Perm.sign τ = 1) :
    rename τ (vandermondeEven n) = vandermondeEven n ∧
    rename τ (vandermondeOdd n) = vandermondeOdd n := by
  constructor
  · simp only [vandermondeEven, map_sum, rename_monomial_prod]
    refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ, hσ, one_mul]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, map_inv, hτ, inv_one, hσ, one_mul]
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl
  · simp only [vandermondeOdd, map_sum, rename_monomial_prod]
    refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ, hσ, one_mul]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, map_inv, hτ, inv_one, hσ, one_mul]
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl

private lemma rename_vandermonde_of_sign_neg_one (n : ℕ) (τ : Perm (Fin n))
    (hτ : Perm.sign τ = -1) :
    rename τ (vandermondeEven n) = vandermondeOdd n ∧
    rename τ (vandermondeOdd n) = vandermondeEven n := by
  constructor
  · simp only [vandermondeEven, vandermondeOdd, map_sum, rename_monomial_prod]
    refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ, hσ, mul_one]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, map_inv, hτ, hσ]; decide
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl
  · simp only [vandermondeEven, vandermondeOdd, map_sum, rename_monomial_prod]
    refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ, hσ]; decide
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, map_inv, hτ, hσ]; decide
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl

/-- `S = V_even + V_odd` is a symmetric integer polynomial in the roots. -/
theorem isSymmetric_vandermondeSum (n : ℕ) :
    (vandermondeEven n + vandermondeOdd n).IsSymmetric := by
  intro τ
  rw [map_add]
  rcases Int.units_eq_one_or (Perm.sign τ) with h1 | hneg
  · obtain ⟨he, ho⟩ := rename_vandermonde_of_sign_one n τ h1
    rw [he, ho]
  · obtain ⟨he, ho⟩ := rename_vandermonde_of_sign_neg_one n τ hneg
    rw [he, ho, add_comm]

/-- `P = V_even · V_odd` is a symmetric integer polynomial in the roots. -/
theorem isSymmetric_vandermondeProd (n : ℕ) :
    (vandermondeEven n * vandermondeOdd n).IsSymmetric := by
  intro τ
  rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign τ) with h1 | hneg
  · obtain ⟨he, ho⟩ := rename_vandermonde_of_sign_one n τ h1
    rw [he, ho]
  · obtain ⟨he, ho⟩ := rename_vandermonde_of_sign_neg_one n τ hneg
    rw [he, ho, mul_comm]

/-- **Universal Stickelberger–Schur Decomposition**: for every degree `n`, there exist
integer polynomials `Q_S, Q_P ∈ ℤ[T_0, …, T_{n-1}]` in the elementary symmetric polynomials
such that `Δ = V² = Q_S(e)² - 4 · Q_P(e)`. -/
theorem exists_discriminant_schur_polys (n : ℕ) :
    ∃ Q_S Q_P : MvPolynomial (Fin n) ℤ,
      rootDiscriminant n =
        ((esymmAlgHom (Fin n) ℤ n Q_S : MvPolynomial (Fin n) ℤ)) ^ 2 -
          4 * ((esymmAlgHom (Fin n) ℤ n Q_P : MvPolynomial (Fin n) ℤ)) := by
  obtain ⟨Q_S, hS⟩ := esymmAlgHom_fin_surjective (R := ℤ) (le_refl n)
    ⟨vandermondeEven n + vandermondeOdd n, isSymmetric_vandermondeSum n⟩
  obtain ⟨Q_P, hP⟩ := esymmAlgHom_fin_surjective (R := ℤ) (le_refl n)
    ⟨vandermondeEven n * vandermondeOdd n, isSymmetric_vandermondeProd n⟩
  refine ⟨Q_S, Q_P, ?_⟩
  have hS' : (esymmAlgHom (Fin n) ℤ n Q_S : MvPolynomial (Fin n) ℤ) =
      vandermondeEven n + vandermondeOdd n := congrArg Subtype.val hS
  have hP' : (esymmAlgHom (Fin n) ℤ n Q_P : MvPolynomial (Fin n) ℤ) =
      vandermondeEven n * vandermondeOdd n := congrArg Subtype.val hP
  rw [hS', hP', rootDiscriminant, vandermondeDet]
  ring

private lemma eval_modEq_of_modEq {n : ℕ} (Q : MvPolynomial (Fin n) ℤ)
    {a b : Fin n → ℤ} (hab : ∀ i, a i ≡ b i [ZMOD 2]) :
    MvPolynomial.eval a Q ≡ MvPolynomial.eval b Q [ZMOD 2] := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [Int.ModEq.refl]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hab i)

/-- **Main Theorem (MathOverflow 361251, Stickelberger–Schur mod 8)**:
For any degree `n`, let `Q_S, Q_P ∈ ℤ[T_0, …, T_{n-1}]` be the Schur symmetric polynomials
representing the degree-`n` discriminant `Δ(a) = Q_S(a)² - 4 Q_P(a)` on coefficient tuples
`a : Fin n → ℤ`. Whenever two monic degree-`n` integer polynomials have congruent coefficients
mod 2 (`∀ i, a i ≡ b i [ZMOD 2]`) and `Δ(a)` is odd, we have `Δ(a) ≡ Δ(b) [ZMOD 8]`. -/
theorem main (n : ℕ) :
    ∃ Δ : MvPolynomial (Fin n) ℤ,
      (esymmAlgHom (Fin n) ℤ n Δ : MvPolynomial (Fin n) ℤ) = rootDiscriminant n ∧
      ∀ a b : Fin n → ℤ,
        (∀ i, a i ≡ b i [ZMOD 2]) →
        Odd (MvPolynomial.eval a Δ) →
        MvPolynomial.eval a Δ ≡ MvPolynomial.eval b Δ [ZMOD 8] := by
  obtain ⟨Q_S, Q_P, hΔ⟩ := exists_discriminant_schur_polys n
  refine ⟨Q_S ^ 2 - 4 * Q_P, ?_, ?_⟩
  · rw [map_sub, map_pow, map_mul, map_ofNat]
    push_cast
    exact hΔ.symm
  · intro a b hab hodd
    have hSa : MvPolynomial.eval a Q_S ≡ MvPolynomial.eval b Q_S [ZMOD 2] :=
      eval_modEq_of_modEq Q_S hab
    have hPa : MvPolynomial.eval a Q_P ≡ MvPolynomial.eval b Q_P [ZMOD 2] :=
      eval_modEq_of_modEq Q_P hab
    obtain ⟨u, hu⟩ : (2 : ℤ) ∣ MvPolynomial.eval b Q_S - MvPolynomial.eval a Q_S :=
      Int.modEq_iff_dvd.mp hSa
    obtain ⟨v, hv⟩ : (2 : ℤ) ∣ MvPolynomial.eval b Q_P - MvPolynomial.eval a Q_P :=
      Int.modEq_iff_dvd.mp hPa
    have hSb : MvPolynomial.eval b Q_S = MvPolynomial.eval a Q_S + 2 * u := by omega
    have hPb : MvPolynomial.eval b Q_P = MvPolynomial.eval a Q_P + 2 * v := by omega
    simp only [map_sub, map_pow, map_mul, map_ofNat] at hodd ⊢
    obtain ⟨k, hk⟩ := hodd
    have hQS_odd : Odd (MvPolynomial.eval a Q_S) := by
      by_contra heven
      rw [Int.not_odd_iff_even] at heven
      obtain ⟨t, ht⟩ := heven
      rw [ht] at hk
      have h2 : (2 : ℤ) ∣ (2 * k + 1) :=
        ⟨2 * t ^ 2 - 2 * MvPolynomial.eval a Q_P, by rw [← hk]; ring⟩
      obtain ⟨r, hr⟩ := h2
      omega
    obtain ⟨m, hm⟩ := hQS_odd
    rw [Int.modEq_iff_dvd, hSb, hPb]
    -- (s + 2u)^2 - 4(p + 2v) - (s^2 - 4p) = 4u(s + u) - 8v, and s = 2m + 1 => u(2m+1+u) is even!
    have hpar : (2 : ℤ) ∣ u * (2 * m + 1 + u) := by
      rcases Int.even_or_odd u with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨r * (2 * m + 1 + (r + r)), ?_⟩; rw [hr]; ring
      · refine ⟨(2 * r + 1) * (m + r + 1), ?_⟩; rw [hr]; ring
    obtain ⟨w, hw⟩ := hpar
    refine ⟨w - v, ?_⟩
    rw [hm]
    calc
      ((2 * m + 1 + 2 * u) ^ 2 - 4 * (MvPolynomial.eval a Q_P + 2 * v)) -
          ((2 * m + 1) ^ 2 - 4 * MvPolynomial.eval a Q_P)
          = 4 * (u * (2 * m + 1 + u)) - 8 * v := by ring
      _ = 4 * (2 * w) - 8 * v := by rw [hw]
      _ = 8 * (w - v) := by ring

end LtsSprint.MO361251

#print axioms LtsSprint.MO361251.exists_discriminant_schur_polys
#print axioms LtsSprint.MO361251.main
