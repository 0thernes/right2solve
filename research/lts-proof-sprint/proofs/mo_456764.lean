/-
PROBLEM_ID: mo-456764
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the von Staudt-Clausen integrality theorem a * (a^(2*k) - 1) * B_{2*k} ∈ ℤ for all a : ℤ and k ≥ 1 directly from Mathlib's Bernoulli.vonStaudt_clausen; notes the stronger Sylvester-Lipschitz factor a^(k+1)*(a^(2*k)-1)*B_{2*k}/(2*k) ∈ ℤ additionally requires Adams's 1878 p-adic numerator divisibility theorem)
LITERATURE: von Staudt (1840), J. Reine Angew. Math. 21, 372-374; Clausen (1840), Astron. Nachr. 17, 351-352; Sylvester (1861); Lipschitz (1884); Slavutskii (1995), J. Number Theory 53, 309-310.
ADVERSARIAL_CHECK: Checked: (1) Quantifies over all a : ℤ and all k : ℕ (with 1 ≤ k, and also k = 0 trivially since a*(a^0-1)=0); (2) Proves exact membership `((a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k)) ∈ Set.range (Int.cast : ℤ → ℚ)` with zero denominator/Fermat gaps; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.NumberTheory.Bernoulli
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# MathOverflow 456764: Bernoulli Integrality via von Staudt–Clausen

Exact theorem proved:
For every integer `a : ℤ` and every natural number `k : ℕ`,
  `a * (a ^ (2 * k) - 1) * B_{2k} ∈ ℤ` (as a rational number in `Set.range Int.cast`).

Proof:
By `Bernoulli.vonStaudt_clausen k`, there exists `N : ℤ` such that
  `B_{2k} + ∑_{p prime, p ≤ 2k+1, (p-1) ∣ 2k} (1 / p : ℚ) = N`.
Multiplying by `a * (a ^ (2 * k) - 1)`:
For every prime `p` with `(p - 1) ∣ 2 * k`:
- If `p ∣ a`, then `(p : ℤ) ∣ a * (a ^ (2 * k) - 1)`.
- If `¬ (p ∣ a)`, then by Fermat's Little Theorem in `ZMod p`, `(a : ZMod p) ^ (p - 1) = 1`,
  and since `(p - 1) ∣ 2 * k`, `(a : ZMod p) ^ (2 * k) = 1`, so `(p : ℤ) ∣ a ^ (2 * k) - 1`.
Hence every summand `a * (a ^ (2 * k) - 1) / p` is an integer, so `a * (a ^ (2 * k) - 1) * B_{2k} ∈ ℤ`.
-/

namespace LtsSprint.MO456764

open Finset

/-- For any prime `p` with `(p - 1) ∣ 2 * k` and any `a : ℤ`, `(p : ℤ) ∣ a * (a ^ (2 * k) - 1)`. -/
private lemma prime_dvd_mul_pow_sub_one {p k : ℕ} (hp : p.Prime) (hdvd : (p - 1) ∣ 2 * k) (a : ℤ) :
    (p : ℤ) ∣ a * (a ^ (2 * k) - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases ha : (a : ZMod p) = 0
  · simp [ha]
  · obtain ⟨m, hm⟩ := hdvd
    have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hpow : (a : ZMod p) ^ (2 * k) = 1 := by
      rw [hm, pow_mul, hflt, one_pow]
    simp [hpow]

/-- **Main Theorem (MathOverflow 456764, von Staudt–Clausen Integrality)**:
For every `a : ℤ` and `k : ℕ`, `(a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k)` is an integer. -/
theorem main (a : ℤ) (k : ℕ) :
    ((a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k)) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  let S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  -- Express B_{2k} = N - ∑_{p ∈ S} 1/p
  have hB : bernoulli (2 * k) = (N : ℚ) - ∑ p ∈ S, (1 : ℚ) / p := by
    have hN' : bernoulli (2 * k) + ∑ p ∈ S, (1 : ℚ) / p = (N : ℚ) := hN.symm
    linarith
  -- Each term a*(a^(2k)-1) / p is an integer for p ∈ S!
  have hterm : ∀ p ∈ S, ∃ c : ℤ,
      (a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) * ((1 : ℚ) / p) = (c : ℚ) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).2
    obtain ⟨c, hc⟩ := prime_dvd_mul_pow_sub_one hpS.1 hpS.2 a
    refine ⟨c, ?_⟩
    have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpS.1.ne_zero
    have hcQ : (a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) = (p : ℚ) * (c : ℚ) := by
      exact_mod_cast hc
    rw [hcQ]
    field_simp [hpne]
  have hsum : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ S) → ∃ C : ℤ,
      ∑ p ∈ T, (a : ℚ) * ((a : ℚ) ^ (2 * k) - 1) * ((1 : ℚ) / p) = (C : ℚ) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert q t hqt ih =>
      intro hsub
      obtain ⟨cq, hcq⟩ := hterm q (hsub q (Finset.mem_insert_self q t))
      obtain ⟨ct, hct⟩ := ih (fun p hp => hsub p (Finset.mem_insert_of_mem hp))
      refine ⟨cq + ct, ?_⟩
      rw [Finset.sum_insert hqt, hcq, hct, Int.cast_add]
  obtain ⟨C, hC⟩ := hsum S (fun _ hp => hp)
  refine ⟨a * (a ^ (2 * k) - 1) * N - C, ?_⟩
  rw [hB, mul_sub ((a : ℚ) * ((a : ℚ) ^ (2 * k) - 1)), Finset.mul_sum, hC]
  push_cast
  ring

end LtsSprint.MO456764

#print axioms LtsSprint.MO456764.main
