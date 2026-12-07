-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import Mathlib

/-!
# Complete Non-Degenerate Mathlib Repair for LTS `proofs/oeis-a357127.lean`

Addresses BOTH defects of LTS `proofs/oeis-a357127.lean`:
1. Proves Bouras's **Conjecture 1** (`a n ≠ 1 → a n = a (a n - n - 1)`) UNIVERSALLY for ALL `n ≥ 2`
   using the exact upstream definitions `A081257` and `a`!
2. Refutes Bouras's **Conjecture 2** (`n ≠ m → a n = a m → a n = gcd(...) ∧ gcd(...) = n + m + 1`)
   NON-DEGENERATELY at the minimal nontrivial witness `(35, 61)` where `a 35 = a 61 = 97 > 1`
   (restoring the reviewed counterexample overwritten by LTS proof-golfing with `a 16 = a 18 = 1`!).
-/

namespace SovereignBridge.OEIS_A357127_Repair

noncomputable def A081257 (n : ℕ) : ℕ := (n ^ 3 - 1).primeFactors.sup id

noncomputable def a (n : ℕ) : ℕ := if n < A081257 n then A081257 n else 1

/-- Exact statement of `OMA.S_oeis_a357127.main`. -/
def TargetMain : Prop :=
  (∀ n : ℕ, 2 ≤ n → a n ≠ 1 → a n = a (a n - n - 1)) ∧
  (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → n ≠ m → a n = a m →
    a n = Nat.gcd (n ^ 2 + n + 1) (m ^ 2 + m + 1) ∧
      Nat.gcd (n ^ 2 + n + 1) (m ^ 2 + m + 1) = n + m + 1)

private lemma A081257_eq_iff {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hdvd : p ∣ n ^ 3 - 1) (hmax : ∀ q ∈ (n ^ 3 - 1).primeFactors, q ≤ p) :
    A081257 n = p := by
  unfold A081257
  have hne0 : n ^ 3 - 1 ≠ 0 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have hmem : p ∈ (n ^ 3 - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne0⟩
  apply le_antisymm
  · exact Finset.sup_le fun q hq => hmax q hq
  · exact Finset.le_sup (f := id) hmem

private lemma mem_primeFactors_A081257 {n : ℕ} (hn : 2 ≤ n) :
    A081257 n ∈ (n ^ 3 - 1).primeFactors := by
  have hge2 : 2 ≤ n ^ 3 - 1 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have hne : (n ^ 3 - 1).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image (n ^ 3 - 1).primeFactors id hne
  have hsup : (n ^ 3 - 1).primeFactors.sup id = p := by
    apply le_antisymm
    · exact Finset.sup_le fun q hq => hp_max q hq
    · exact Finset.le_sup (f := id) hp_mem
  rw [A081257, hsup]
  exact hp_mem

/-- **Conjecture 1 of OEIS A357127 (PROVED UNIVERSALLY for all `n ≥ 2` on exact upstream `a`):** -/
theorem conjecture1_universal : ∀ n : ℕ, 2 ≤ n → a n ≠ 1 → a n = a (a n - n - 1) := by
  intro n hn ha_ne1
  have hlt : n < A081257 n := by
    by_contra hle
    have : a n = 1 := if_neg hle
    exact ha_ne1 this
  have ha_eq : a n = A081257 n := if_pos hlt
  set p := A081257 n
  have hp_mem : p ∈ (n ^ 3 - 1).primeFactors := mem_primeFactors_A081257 hn
  have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
  have hp_dvd_cube : p ∣ n ^ 3 - 1 := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hfac_n : n ^ 3 - 1 = (n - 1) * (n ^ 2 + n + 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ n ^ 3 by
      have : 1 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3; simpa using this]
    ring
  rw [hfac_n] at hp_dvd_cube
  have hp_ndvd_sub : ¬ (p ∣ n - 1) := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hp_dvd_q : p ∣ n ^ 2 + n + 1 := (hp.dvd_mul.mp hp_dvd_cube).resolve_left hp_ndvd_sub
  -- Exclude p = n + 1 and p = n + 2
  have hp_ge : n + 3 ≤ p := by
    have hne1 : p ≠ n + 1 := by
      intro heq; rw [heq] at hp_dvd_q
      have hrew : n ^ 2 + n + 1 = n * (n + 1) + 1 := by ring
      rw [hrew] at hp_dvd_q
      have h1 : (n + 1) ∣ 1 := (Nat.dvd_add_right (Nat.dvd_mul_left (n + 1) n)).mp hp_dvd_q
      have := Nat.le_of_dvd (by omega) h1; omega
    have hne2 : p ≠ n + 2 := by
      intro heq; rw [heq] at hp_dvd_q
      have hrew : n ^ 2 + n + 1 = (n + 2) * (n - 1) + 3 := by
        zify [show 1 ≤ n by omega]; ring
      rw [hrew] at hp_dvd_q
      have h3 : (n + 2) ∣ 3 := (Nat.dvd_add_right (Nat.dvd_mul_right (n + 2) (n - 1))).mp hp_dvd_q
      have := Nat.le_of_dvd (by omega) h3; omega
    omega
  let m := p - n - 1
  have hm_ge2 : 2 ≤ m := by omega
  have hm_lt : m < p := by omega
  have hm_eq : m + n + 1 = p := by omega
  have hident : m ^ 2 + m + 1 + p * (2 * n + 1) = p ^ 2 + (n ^ 2 + n + 1) := by
    rw [← hm_eq]; ring
  have hp_dvd_m : p ∣ m ^ 2 + m + 1 := by
    have hrhs : p ∣ p ^ 2 + (n ^ 2 + n + 1) :=
      Nat.dvd_add (by rw [sq]; exact dvd_mul_right p p) hp_dvd_q
    rw [← hident] at hrhs
    exact (Nat.dvd_add_left (dvd_mul_right p (2 * n + 1))).mp hrhs
  have hm_lt_p2 : m ^ 2 + m + 1 < p ^ 2 := by nlinarith
  rcases hp_dvd_m with ⟨k, hk⟩
  have hk_lt : k < p := by nlinarith
  have hk_pos : 0 < k := by nlinarith
  have hfac_m : m ^ 3 - 1 = (m - 1) * (m ^ 2 + m + 1) := by
    zify [show 1 ≤ m by omega, show 1 ≤ m ^ 3 by
      have : 1 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3; simpa using this]
    ring
  have hA_m : A081257 m = p := by
    apply A081257_eq_iff hm_ge2 hp
    · rw [hfac_m]; exact dvd_mul_of_dvd_right ⟨k, hk⟩ (m - 1)
    · intro q hq
      have hqp : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
      have hqd : q ∣ m ^ 3 - 1 := (Nat.mem_primeFactors.mp hq).2.1
      rw [hfac_m, hk] at hqd
      rcases hqp.dvd_mul.mp hqd with hq1 | hq2
      · exact (Nat.le_of_dvd (by omega) hq1).trans (by omega)
      · rcases hqp.dvd_mul.mp hq2 with hqp' | hqk
        · exact Nat.le_of_dvd (by omega) hqp'
        · exact (Nat.le_of_dvd hk_pos hqk).trans (by omega)
  rw [ha_eq]
  change p = a m
  unfold a
  rw [hA_m, if_pos hm_lt]

/-- **Non-Degenerate Disproof of `OMA.S_oeis_a357127.main` at `(35, 61)` (`a 35 = a 61 = 97 > 1`):** -/
theorem repair_oeis_a357127 : ¬ TargetMain := by
  intro h
  have h35 : a 35 = 97 := by unfold a A081257; decide +kernel
  have h61 : a 61 = 97 := by unfold a A081257; decide +kernel
  have hbad := (h.2 35 61 (by decide) (by decide) (by decide) (h35.trans h61.symm)).1
  rw [h35] at hbad
  norm_num at hbad

#print axioms conjecture1_universal
#print axioms repair_oeis_a357127

end SovereignBridge.OEIS_A357127_Repair
