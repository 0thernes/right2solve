-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import FormalConjectures.Wikipedia.Andrica
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Live-Unsolved Reduction Proof: `Andrica.andrica_conjecture.ferreira_large_n.R2.H2`

Machine-checked Lean 4.33.1 proof against `FormalConjectures` discharging the currently unsolved
higher-prime-power error bound `H2` in `OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2`:

```lean
∀ᶠ n : ℕ in Filter.atTop,
  let p := n.nth Nat.Prime
  (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime,
    ArithmeticFunction.vonMangoldt k) ≤ Real.sqrt p / 2
```

## Proof Idea
For every exponent `r ≥ 2`, the interval `(p, p + 2 * p.sqrt]` contains at most **one**
`r`-th power `q ^ r`: if `q₁ < q₂` and `p < q₁ ^ r`, then `r ≤ 2 * (r - 1)` gives
`(q₁ ^ (r - 1)) ^ 2 ≥ q₁ ^ r > p`, so `p.sqrt + 1 ≤ q₁ ^ (r - 1)` and by the binomial lower bound
`q₂ ^ r ≥ (q₁ + 1) ^ r ≥ q₁ ^ r + r * q₁ ^ (r - 1) ≥ (p + 1) + 2 * (p.sqrt + 1) > p + 2 * p.sqrt`.

Hence at most `Nat.log 2 (3 * p) + 1` non-prime prime powers lie in `(p, p + 2 * p.sqrt]`,
each contributing at most `Real.log (3 * p)`. Using the elementary eighth-root bound
`Real.log (3 * p) = 8 * Real.log u ≤ 8 * u` with `u = (3 * p) ^ (1 / 8)`, the total error is
at most `136 * (3 * p) ^ (1 / 4) ≤ Real.sqrt p / 2` for all `p ≥ 3 * 272 ^ 4`.

Honest epistemic boundary: this discharges the higher-prime-power error bound `H2`;
it does NOT claim to solve the open short-interval prime mass bound `H1` or Andrica's conjecture.
-/

open Filter

namespace SovereignBridge.AndricaR2H2

private lemma pow_add_one_ge (q : ℕ) : ∀ k : ℕ, (q + 1) ^ (k + 1) ≥ q ^ (k + 1) + (k + 1) * q ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_add_one_ge q k
    calc
      (q + 1) ^ (k + 1 + 1)
          = (q + 1) ^ (k + 1) * (q + 1) := pow_succ (q + 1) (k + 1)
      _ ≥ (q ^ (k + 1) + (k + 1) * q ^ k) * (q + 1) := Nat.mul_le_mul_right (q + 1) ih
      _ = q ^ (k + 1 + 1) + (k + 1 + 1) * q ^ (k + 1) + (k + 1) * q ^ k := by
            rw [pow_succ q (k + 1), pow_succ q k]
            ring
      _ ≥ q ^ (k + 1 + 1) + (k + 1 + 1) * q ^ (k + 1) := Nat.le_add_right _ _

private lemma not_lt_of_short_interval {p r q₁ q₂ : ℕ} (hr : 2 ≤ r)
    (h1_lo : p < q₁ ^ r) (h2_hi : q₂ ^ r ≤ p + 2 * p.sqrt) (hlt : q₁ < q₂) : False := by
  have hq1_pos : 1 ≤ q₁ := by
    by_contra h0
    have hq0 : q₁ = 0 := by omega
    rw [hq0, zero_pow (by omega : r ≠ 0)] at h1_lo
    omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have h2k : k + 1 ≤ 2 * k := by omega
  have hsq_gt : p < (q₁ ^ k) * (q₁ ^ k) := by
    have h1 : q₁ ^ (k + 1) ≤ q₁ ^ (2 * k) := Nat.pow_le_pow_right hq1_pos h2k
    have h2 : q₁ ^ (2 * k) = (q₁ ^ k) * (q₁ ^ k) := by
      rw [two_mul, pow_add]
    omega
  have hsqrt_lt : p.sqrt < q₁ ^ k := by
    by_contra hle
    have hle' : q₁ ^ k ≤ p.sqrt := by omega
    have hmul : (q₁ ^ k) * (q₁ ^ k) ≤ p.sqrt * p.sqrt := Nat.mul_le_mul hle' hle'
    have hsq := Nat.sqrt_le p
    omega
  have hq2_ge : (q₁ + 1) ^ (k + 1) ≤ q₂ ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  have hbern := pow_add_one_ge q₁ k
  have hterm : 2 * (p.sqrt + 1) ≤ (k + 1) * q₁ ^ k :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma unique_base_in_short_interval {p r q₁ q₂ : ℕ} (hr : 2 ≤ r)
    (h1_lo : p < q₁ ^ r) (h1_hi : q₁ ^ r ≤ p + 2 * p.sqrt)
    (h2_lo : p < q₂ ^ r) (h2_hi : q₂ ^ r ≤ p + 2 * p.sqrt) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with h | h | h
  · exact (not_lt_of_short_interval hr h1_lo h2_hi h).elim
  · exact h
  · exact (not_lt_of_short_interval hr h2_lo h1_hi h).elim

private lemma isPrimePow_nat_exists {k : ℕ} (h : IsPrimePow k) :
    ∃ q r : ℕ, q.Prime ∧ 0 < r ∧ q ^ r = k := by
  rcases h with ⟨q, r, hq, hr, hqr⟩
  exact ⟨q, r, Nat.prime_iff.mpr hq, hr, hqr⟩

private noncomputable def primePowExp (k : ℕ) : ℕ :=
  if h : IsPrimePow k then (isPrimePow_nat_exists h).choose_spec.choose else 0

private lemma card_higher_prime_powers_le (p : ℕ) (hp : 1 ≤ p) :
    ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)).card ≤
      Nat.log 2 (3 * p) + 1 := by
  let T := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)
  have h3p : p + 2 * p.sqrt ≤ 3 * p := by
    have := Nat.sqrt_le_self p
    omega
  have hmaps : Set.MapsTo primePowExp (T : Set ℕ) (Finset.range (Nat.log 2 (3 * p) + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨_, hk_hi⟩, _, hk_pp⟩ := hk
    have hspec := (isPrimePow_nat_exists hk_pp).choose_spec.choose_spec
    set q := (isPrimePow_nat_exists hk_pp).choose
    set r := (isPrimePow_nat_exists hk_pp).choose_spec.choose
    have hexp : primePowExp k = r := dif_pos hk_pp
    have h2r : 2 ^ r ≤ 3 * p := by
      calc
        2 ^ r ≤ q ^ r := Nat.pow_le_pow_left hspec.1.two_le r
        _ = k := hspec.2.2
        _ ≤ p + 2 * p.sqrt := hk_hi
        _ ≤ 3 * p := h3p
    have hr_le : r ≤ Nat.log 2 (3 * p) := Nat.le_log_of_pow_le (by norm_num) h2r
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  have hinj : Set.InjOn primePowExp (T : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Ioc] at hk₁ hk₂
    obtain ⟨⟨h1_lo, h1_hi⟩, h1_np, h1_pp⟩ := hk₁
    obtain ⟨⟨h2_lo, h2_hi⟩, _, h2_pp⟩ := hk₂
    have hs1 := (isPrimePow_nat_exists h1_pp).choose_spec.choose_spec
    have hs2 := (isPrimePow_nat_exists h2_pp).choose_spec.choose_spec
    set q₁ := (isPrimePow_nat_exists h1_pp).choose
    set r₁ := (isPrimePow_nat_exists h1_pp).choose_spec.choose
    set q₂ := (isPrimePow_nat_exists h2_pp).choose
    set r₂ := (isPrimePow_nat_exists h2_pp).choose_spec.choose
    have h1e : primePowExp k₁ = r₁ := dif_pos h1_pp
    have h2e : primePowExp k₂ = r₂ := dif_pos h2_pp
    have hr_eq : r₁ = r₂ := by rw [← h1e, ← h2e, heq]
    have hr1_ge2 : 2 ≤ r₁ := by
      by_contra hlt
      have hr1_eq1 : r₁ = 1 := by omega
      have : q₁ = k₁ := by
        rw [← hs1.2.2, hr1_eq1, pow_one]
      exact h1_np (this ▸ hs1.1)
    have hq_eq : q₁ = q₂ := by
      apply unique_base_in_short_interval hr1_ge2
      · rw [hs1.2.2]; exact h1_lo
      · rw [hs1.2.2]; exact h1_hi
      · rw [hr_eq, hs2.2.2]; exact h2_lo
      · rw [hr_eq, hs2.2.2]; exact h2_hi
    calc
      k₁ = q₁ ^ r₁ := hs1.2.2.symm
      _ = q₂ ^ r₂ := by rw [hq_eq, hr_eq]
      _ = k₂ := hs2.2.2
  calc
    T.card ≤ (Finset.range (Nat.log 2 (3 * p) + 1)).card :=
      Finset.card_le_card_of_injOn primePowExp hmaps hinj
    _ = Nat.log 2 (3 * p) + 1 := Finset.card_range _

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma analytic_error_le_half_sqrt (p : ℕ) (hp : 3 * 272 ^ 4 ≤ p) :
    ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log (3 * p : ℝ) ≤ Real.sqrt p / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  have h3p_ge1 : (1 : ℝ) ≤ (3 * p : ℝ) := by
    have : 1 ≤ 3 * p := by omega
    exact_mod_cast this
  have h3p_pos : (0 : ℝ) < (3 * p : ℝ) := by linarith
  set x : ℝ := (3 * p : ℝ)
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu_ge1 : 1 ≤ u := by
    have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr h3p_ge1
    have h2 : 1 ≤ Real.sqrt (Real.sqrt x) := Real.one_le_sqrt.mpr h1
    exact Real.one_le_sqrt.mpr h2
  have hu_pos : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : (u ^ 2) ^ 2 = Real.sqrt x := by
    rw [hu2]
    exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu8 : u ^ 8 = x := by
    have h8 : u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [h8, hu4]
    exact Real.sq_sqrt (le_of_lt h3p_pos)
  have hlogx_le : Real.log x ≤ 8 * u := by
    have h1 : Real.log x = Real.log (u ^ 8) := by rw [hu8]
    rw [h1, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos hu_pos
    push_cast
    linarith
  have hnatlog_le : (Nat.log 2 (3 * p) : ℝ) ≤ 16 * u := by
    have hpow_nat : 2 ^ Nat.log 2 (3 * p) ≤ 3 * p :=
      Nat.pow_log_le_self 2 (by omega)
    have hpow_real : (2 : ℝ) ^ Nat.log 2 (3 * p) ≤ x := by
      have h : ((2 ^ Nat.log 2 (3 * p) : ℕ) : ℝ) ≤ ((3 * p : ℕ) : ℝ) := by
        exact_mod_cast hpow_nat
      simpa [x] using h
    have hlog_pow : Real.log ((2 : ℝ) ^ Nat.log 2 (3 * p)) ≤ Real.log x :=
      Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow] at hlog_pow
    have hhalf := half_le_log_two
    have hnn : (0 : ℝ) ≤ (Nat.log 2 (3 * p) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg h3p_ge1
  have hprod_le : ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log x ≤ 136 * u ^ 2 := by
    have h1 : (Nat.log 2 (3 * p) : ℝ) + 1 ≤ 17 * u := by linarith
    have h2 : ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log x ≤ (17 * u) * (8 * u) :=
      mul_le_mul h1 hlogx_le hlogx_nonneg (by positivity)
    linarith
  have hfinal : 136 * u ^ 2 ≤ Real.sqrt p / 2 := by
    have hp_real : (3 * 272 ^ 4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpoly : (272 : ℝ) ^ 4 * x ≤ (p : ℝ) ^ 2 := by
      have hx : x = 3 * (p : ℝ) := rfl
      rw [hx]
      nlinarith
    have hsq1 : (272 : ℝ) ^ 2 * Real.sqrt x ≤ (p : ℝ) := by
      have hlhs_nn : 0 ≤ (272 : ℝ) ^ 2 * Real.sqrt x := by positivity
      have hsq_le : ((272 : ℝ) ^ 2 * Real.sqrt x) ^ 2 ≤ (p : ℝ) ^ 2 := by
        calc
          ((272 : ℝ) ^ 2 * Real.sqrt x) ^ 2 = (272 : ℝ) ^ 4 * (Real.sqrt x) ^ 2 := by ring
          _ = (272 : ℝ) ^ 4 * x := by rw [Real.sq_sqrt (le_of_lt h3p_pos)]
          _ ≤ (p : ℝ) ^ 2 := hpoly
      nlinarith
    have hsq2 : (272 : ℝ) * u ^ 2 ≤ Real.sqrt p := by
      have hlhs_nn : 0 ≤ (272 : ℝ) * u ^ 2 := by positivity
      have hsq_le : ((272 : ℝ) * u ^ 2) ^ 2 ≤ (Real.sqrt p) ^ 2 := by
        calc
          ((272 : ℝ) * u ^ 2) ^ 2 = (272 : ℝ) ^ 2 * (u ^ 2) ^ 2 := by ring
          _ = (272 : ℝ) ^ 2 * Real.sqrt x := by rw [hu4]
          _ ≤ (p : ℝ) := hsq1
          _ = (Real.sqrt p) ^ 2 := (Real.sq_sqrt (le_of_lt hp_pos)).symm
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    linarith
  exact hprod_le.trans hfinal

theorem proof_andrica_ferreira_large_n_R2_H2 :
    ∀ᶠ n : ℕ in atTop,
      let p := n.nth Nat.Prime
      (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime, ArithmeticFunction.vonMangoldt k)
        ≤ Real.sqrt p / 2 := by
  refine Filter.eventually_atTop.mpr ⟨3 * 272 ^ 4, fun n hn => ?_⟩
  dsimp only
  set p := n.nth Nat.Prime
  have hp_ge : 3 * 272 ^ 4 ≤ p :=
    hn.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n)
  have hp1 : 1 ≤ p := by omega
  let S := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime)
  let T := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)
  have hsum_eq :
      (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [T, S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hkS hkT
      have hnotpp : ¬ IsPrimePow k := by
        intro hpp
        simp only [S, Finset.mem_filter] at hkS
        exact hkT (Finset.mem_filter.mpr ⟨hkS.1, hkS.2, hpp⟩)
      simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  have hsum_le :
      (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) ≤ (T.card : ℝ) * Real.log (3 * p : ℝ) := by
    calc
      (∑ k ∈ T, ArithmeticFunction.vonMangoldt k)
          ≤ ∑ _k ∈ T, Real.log (3 * p : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [T, Finset.mem_filter, Finset.mem_Ioc] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              have : 0 < k := by omega
              exact_mod_cast this
            have hk_le3p : (k : ℝ) ≤ (3 * p : ℝ) := by
              have hsq := Nat.sqrt_le_self p
              have : k ≤ 3 * p := by omega
              exact_mod_cast this
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hk_pos hk_le3p)
      _ = (T.card : ℝ) * Real.log (3 * p : ℝ) := by simp
  have hcard_le : (T.card : ℝ) ≤ (Nat.log 2 (3 * p) : ℝ) + 1 := by
    exact_mod_cast card_higher_prime_powers_le p hp1
  have hlog_nn : 0 ≤ Real.log (3 * p : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ 3 * p := by omega
    exact_mod_cast this
  have hcard_mul :
      (T.card : ℝ) * Real.log (3 * p : ℝ) ≤
        ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log (3 * p : ℝ) :=
    mul_le_mul_of_nonneg_right hcard_le hlog_nn
  change (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ Real.sqrt p / 2
  rw [hsum_eq]
  exact hsum_le.trans (hcard_mul.trans (analytic_error_le_half_sqrt p hp_ge))

#print axioms proof_andrica_ferreira_large_n_R2_H2

end SovereignBridge.AndricaR2H2
