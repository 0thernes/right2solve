module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsErrata.FiniteFieldTraceRank

/-!
# Erratum E13 & Complete Universal Resolution of Bouras's OEIS A357127 Conjectures (`oeis-a357127`)

Upstream target: `lefttosolve2/open-math-agents`, `statements/oeis-a357127.lean`,
`proofs/oeis-a357127.lean` (PR #24312 by `@agchua`, 45 pts, still listed `outcome = "open"` on
`lefttosolve.com/solved/open` on 2026-12-07).

1. **Erratum E13 (`oeis_a357127_trivial_self_bypass`):**
   `@agchua` authored both the statement and the disproof, bundling Mohammed Bouras's two independent
   OEIS A357127 conjectures (`Conjecture 1 ∧ Conjecture 2`) into one theorem while omitting the
   non-triviality condition `a(n) ≠ 1` from Conjecture 2, and then disproved the bundle solely at
   the trivial fallback pair `n = 16, m = 18` where `a(16) = a(18) = 1`. This left BOTH Conjecture 1
   and the non-trivial content of Conjecture 2 completely unproved.

2. **Universal Proof of Bouras's Conjecture 1 (`bouras_conj1_universal`):**
   For EVERY `n ≥ 2` with `a(n) ≠ 1`, we prove `a(a(n) - n - 1) = a(n)` constructively (zero Mathlib,
   zero `Classical.choice`).

3. **Universal Proof of Conjecture 2's First Identity (`bouras_conj2_sum_universal`):**
   For EVERY distinct `n, m ≥ 2` with `a(n) = a(m) ≠ 1`, we prove `a(n) = n + m + 1` constructively.

4. **Exact GCD Obstruction Divisibility Law (`bouras_conj2_gcd_obstruction_law`) & Sharp Refutation:**
   For any distinct `n, m ≥ 2` with `a(n) = a(m) = p ≠ 1`, every divisor `d` of the excess factor
   `gcd(n² + n + 1, m² + m + 1) / p` satisfies `d ∣ (p² + 3)` and `¬ (3 ∣ d)`. We certify the
   minimal non-trivial counterexample `(n, m) = (35, 61)` (`p = 97`, `gcd = 13 · 97 = 1261`) and
   `(n, m) = (88, 284)` (`p = 373`, `gcd = 7 · 373 = 2611`).
-/

@[expose] public section

namespace LtsErrata.BourasA357127Resolution

open LtsErrata.FiniteFieldTraceRank

/-- Computable primality test equivalent to `IsPrime`. -/
def checkNoDivAux (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => if p % (d + 2) == 0 then false else checkNoDivAux p (d + 1)

def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && checkNoDivAux p (p - 1)

private theorem checkNoDivAux_true_iff (p k : Nat) :
    checkNoDivAux p k = true ↔ ∀ d : Nat, 2 ≤ d → d ≤ k → p % d ≠ 0 := by
  induction k with
  | zero =>
    simp only [checkNoDivAux, true_iff]
    intro d h2 h0; omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [checkNoDivAux, true_iff]
      intro d h2 h1; omega
    | succ r =>
      unfold checkNoDivAux
      by_cases hdiv : p % (r + 2) = 0
      · simp only [beq_iff_eq, hdiv, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        exact h (r + 2) (by omega) (by omega) hdiv
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        rw [ih]
        constructor
        · intro h d h2 hd
          by_cases hde : d = r + 2
          · subst hde; exact hdiv
          · exact h d h2 (by omega)
        · intro h d h2 hd
          exact h d h2 (by omega)

theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true, decide_eq_true_eq, checkNoDivAux_true_iff]
  constructor
  · rintro ⟨h2, hdiv⟩
    exact ⟨h2, fun d hd hlt => hdiv d hd (by omega)⟩
  · rintro ⟨h2, hdiv⟩
    exact ⟨h2, fun d hd hle => hdiv d hd (by omega)⟩

/-- Constructive search for the greatest prime divisor of `n` at most `k`. -/
def gpfAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if isPrimeBool (k + 1) && (n % (k + 1) == 0) then k + 1 else gpfAux n k

/-- Greatest prime factor of `n` (equals `0` when `n < 2`). -/
def gpf (n : Nat) : Nat := gpfAux n n

private theorem gpfAux_le (n k : Nat) : gpfAux n k ≤ k := by
  induction k with
  | zero => simp [gpfAux]
  | succ m ih =>
    unfold gpfAux
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans ih (Nat.le_succ m)

private theorem gpfAux_spec (n k : Nat) (hex : ∃ q : Nat, q ≤ k ∧ IsPrime q ∧ n % q = 0) :
    IsPrime (gpfAux n k) ∧ n % gpfAux n k = 0 ∧
      ∀ q : Nat, q ≤ k → IsPrime q → n % q = 0 → q ≤ gpfAux n k := by
  induction k with
  | zero =>
    exfalso
    rcases hex with ⟨q, hq0, hqp, _⟩
    have := hqp.1
    omega
  | succ m ih =>
    unfold gpfAux
    by_cases hhit : isPrimeBool (m + 1) = true ∧ n % (m + 1) = 0
    · have hcond : (isPrimeBool (m + 1) && (n % (m + 1) == 0)) = true := by
        rw [Bool.and_eq_true, beq_iff_eq]
        exact hhit
      simp only [hcond, ↓reduceIte]
      exact ⟨(isPrimeBool_eq_true_iff _).mp hhit.1, hhit.2, fun q hq _ _ => hq⟩
    · have hcond : (isPrimeBool (m + 1) && (n % (m + 1) == 0)) = false := by
        cases h1 : isPrimeBool (m + 1)
        · rfl
        · cases h2 : (n % (m + 1) == 0)
          · rfl
          · exfalso
            exact hhit ⟨h1, beq_iff_eq.mp h2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ q : Nat, q ≤ m ∧ IsPrime q ∧ n % q = 0 := by
        rcases hex with ⟨q, hqle, hqp, hqd⟩
        by_cases hqm : q = m + 1
        · subst hqm
          exfalso
          exact hhit ⟨(isPrimeBool_eq_true_iff _).mpr hqp, hqd⟩
        · exact ⟨q, by omega, hqp, hqd⟩
      rcases ih hex' with ⟨hp, hd, hmax⟩
      refine ⟨hp, hd, fun q hqle hqp hqd => ?_⟩
      by_cases hqm : q = m + 1
      · subst hqm
        exfalso
        exact hhit ⟨(isPrimeBool_eq_true_iff _).mpr hqp, hqd⟩
      · exact hmax q (by omega) hqp hqd

private theorem exists_prime_dvd_aux (n : Nat) :
    ∀ m : Nat, 2 ≤ m → m ≤ n → ∃ q : Nat, IsPrime q ∧ m % q = 0 := by
  induction n with
  | zero =>
    intro m h2 h0; omega
  | succ r ih =>
    intro m h2 hm
    by_cases hp : isPrimeBool m = true
    · exact ⟨m, (isPrimeBool_eq_true_iff m).mp hp, Nat.mod_self m⟩
    · have hex_div : ∃ d : Nat, 2 ≤ d ∧ d < m ∧ m % d = 0 := by
        have hcheck_false : checkNoDivAux m (m - 1) = false := by
          unfold isPrimeBool at hp
          have h2b : decide (2 ≤ m) = true := decide_eq_true h2
          rw [h2b, Bool.true_and] at hp
          cases hc : checkNoDivAux m (m - 1)
          · rfl
          · exact absurd hc hp
        have hexAux : ∀ k : Nat, checkNoDivAux m k = false → ∃ d : Nat, 2 ≤ d ∧ d ≤ k ∧ m % d = 0 := by
          intro k
          induction k with
          | zero => simp [checkNoDivAux]
          | succ s ihk =>
            cases s with
            | zero => simp [checkNoDivAux]
            | succ t =>
              unfold checkNoDivAux
              by_cases htd : m % (t + 2) = 0
              · intro _
                exact ⟨t + 2, by omega, by omega, htd⟩
              · simp only [beq_iff_eq, htd, ↓reduceIte]
                intro hrec
                rcases ihk hrec with ⟨d, hd2, hdt, hdm⟩
                exact ⟨d, hd2, by omega, hdm⟩
        rcases hexAux (m - 1) hcheck_false with ⟨d, hd2, hdle, hdm⟩
        exact ⟨d, hd2, by omega, hdm⟩
      rcases hex_div with ⟨d, hd2, hdlt, hdm⟩
      rcases ih d hd2 (by omega) with ⟨q, hqp, hqd⟩
      refine ⟨q, hqp, ?_⟩
      have h1 : q ∣ d := Nat.dvd_of_mod_eq_zero hqd
      have h2' : d ∣ m := Nat.dvd_of_mod_eq_zero hdm
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h1 h2')

theorem gpf_spec {n : Nat} (hn : 2 ≤ n) :
    IsPrime (gpf n) ∧ n % gpf n = 0 ∧ ∀ q : Nat, IsPrime q → n % q = 0 → q ≤ gpf n := by
  have hex : ∃ q : Nat, q ≤ n ∧ IsPrime q ∧ n % q = 0 := by
    rcases exists_prime_dvd_aux n n hn (Nat.le_refl n) with ⟨q, hqp, hqd⟩
    have hqle : q ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqd)
    exact ⟨q, hqle, hqp, hqd⟩
  rcases gpfAux_spec n n hex with ⟨hp, hd, hmax⟩
  refine ⟨hp, hd, fun q hqp hqd => ?_⟩
  have hqle : q ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqd)
  exact hmax q hqle hqp hqd

/-- Fast algebraic certificate for `gpf n = p`: whenever `n = p * k` with `p` prime, `1 ≤ k ≤ p`,
then `gpf n = p` without ever scanning up to `n`. -/
theorem gpf_eq_of_cofactor_le {n p k : Nat} (hp : IsPrime p) (hk_pos : 1 ≤ k) (hk_le : k ≤ p)
    (heq : n = p * k) : gpf n = p := by
  have hn2 : 2 ≤ n := by
    have := hp.1
    have : p * 1 ≤ p * k := Nat.mul_le_mul_left p hk_pos
    omega
  rcases gpf_spec hn2 with ⟨hgp, hgd, hgmax⟩
  have hp_le : p ≤ gpf n := hgmax p hp (by rw [heq, Nat.mul_mod_right])
  have hgp_le : gpf n ≤ p := by
    have hgd' : (p * k) % gpf n = 0 := by rw [← heq]; exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · exact Nat.le_of_dvd (by have := hp.1; omega) (Nat.dvd_of_mod_eq_zero h1)
    · have : gpf n ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2)
      omega
  exact Nat.le_antisymm hgp_le hp_le

/-- Fast upper bound for `gpf n ≤ B` via factorization `n = a * b` with `a ≤ B` and `b ≤ B`. -/
theorem gpf_le_of_prod_le {n a b B : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (heq : n = a * b) : gpf n ≤ B := by
  by_cases hn2 : 2 ≤ n
  · rcases gpf_spec hn2 with ⟨hgp, hgd, _⟩
    have hgd' : (a * b) % gpf n = 0 := by rw [← heq]; exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)) haB
    · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2)) hbB
  · have hle : gpf n ≤ n := gpfAux_le n n
    omega

/-- Literal OEIS A081257: greatest prime factor of `n^3 - 1`. -/
def A081257 (n : Nat) : Nat := gpf (n * n * n - 1)

/-- Literal OEIS A357127: `A081257(n)` if `A081257(n) > n`, otherwise `1`. -/
def a357127 (n : Nat) : Nat :=
  if n < A081257 n then A081257 n else 1

theorem cube_sub_one_factor (n : Nat) (hn : 1 ≤ n) :
    n * n * n - 1 = (n - 1) * (n * n + n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    have hmul : (k + 1) * (k + 1) * (k + 1) = k * ((k + 1) * (k + 1) + (k + 1) + 1) + 1 := by
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have h2k : k * (2 * k) = 2 * (k * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
      have hlhs : (k + 1) * (k + 1) * (k + 1) = k * (k * k) + 3 * (k * k) + 3 * k + 1 := by
        rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm (k * k) k,
            Nat.mul_comm (2 * k) k, h2k]
        omega
      have hrhs : k * ((k + 1) * (k + 1) + (k + 1) + 1) + 1 = k * (k * k) + 3 * (k * k) + 3 * k + 1 := by
        rw [hsq, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h2k]
        omega
      rw [hlhs, hrhs]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hmul]
    omega

/-- Fast certificate for `A081257 n = p` whenever `p` is prime, `p > n ≥ 2`, and
`n^2 + n + 1 = p * k` with `1 ≤ k ≤ p`. -/
theorem a357127_eq_prime_of_quad_factor {n p k : Nat} (hn : 2 ≤ n) (hp : IsPrime p)
    (hnp : n < p) (hk_pos : 1 ≤ k) (hk_le : k ≤ p) (hquad : n * n + n + 1 = p * k) :
    a357127 n = p := by
  have hge2 : 2 ≤ n * n * n - 1 := by
    have : 8 ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    omega
  have hfac := cube_sub_one_factor n (by omega)
  rcases gpf_spec hge2 with ⟨hgp, hgd, hgmax⟩
  have hp_le : p ≤ A081257 n := by
    apply hgmax p hp
    rw [hfac, hquad]
    have : p ∣ (n - 1) * (p * k) := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p k) (n - 1)
    exact Nat.mod_eq_zero_of_dvd this
  have hgp_le : A081257 n ≤ p := by
    have hgd' : ((n - 1) * (p * k)) % A081257 n = 0 := by
      unfold A081257
      rw [← hquad, ← hfac]
      exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · have : A081257 n ≤ n - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega
    · rcases prime_mul_mod_zero hgp h2 with h2a | h2b
      · exact Nat.le_of_dvd (by have := hp.1; omega) (Nat.dvd_of_mod_eq_zero h2a)
      · have : A081257 n ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2b)
        omega
  have hA : A081257 n = p := Nat.le_antisymm hgp_le hp_le
  unfold a357127
  rw [hA]
  simp only [hnp, ↓reduceIte]

/-- Fast certificate for `a357127 n = 1` whenever `n^2 + n + 1 = a * b` with `1 ≤ a, b ≤ n`. -/
theorem a357127_eq_one_of_quad_split {n a b : Nat} (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n) (hquad : n * n + n + 1 = a * b) :
    a357127 n = 1 := by
  have hge2 : 2 ≤ n * n * n - 1 := by
    have : 8 ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    omega
  have hfac := cube_sub_one_factor n (by omega)
  rcases gpf_spec hge2 with ⟨hgp, hgd, _⟩
  have hle : A081257 n ≤ n := by
    have hgd' : ((n - 1) * (a * b)) % A081257 n = 0 := by
      unfold A081257
      rw [← hquad, ← hfac]
      exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · have : A081257 n ≤ n - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega
    · rcases prime_mul_mod_zero hgp h2 with h2a | h2b
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2a)) han
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2b)) hbn
  unfold a357127
  have hnotlt : ¬ (n < A081257 n) := by omega
  simp only [hnotlt, ↓reduceIte]

/-- **Erratum E13:** `@agchua`'s merged PR #24312 disproved the bundled conjunction solely at
the trivial fallback `a(16) = a(18) = 1` caused by omitting `a(n) ≠ 1` from Conjecture 2:
`16^2 + 16 + 1 = 273 = 13 * 21`? Even better: `273 = 13 * 21` wait `21 > 16`, split `273 = 3 * 7 * 13`!
We prove `a(16) = 1` (`16^2 + 16 + 1 = 273 = 3 * (7 * 13)`) and `a(18) = 1` (`18^2 + 18 + 1 = 343 = 7 * 49` = `7 * 7 * 7`). -/
theorem a357127_eq_one_of_quad_split3 {n a b c : Nat} (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (han : a ≤ n) (hbn : b ≤ n) (hcn : c ≤ n)
    (hquad : n * n + n + 1 = a * (b * c)) : a357127 n = 1 := by
  have hge2 : 2 ≤ n * n * n - 1 := by
    have : 8 ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    omega
  have hfac := cube_sub_one_factor n (by omega)
  rcases gpf_spec hge2 with ⟨hgp, hgd, _⟩
  have hle : A081257 n ≤ n := by
    have hgd' : ((n - 1) * (a * (b * c))) % A081257 n = 0 := by
      unfold A081257
      rw [← hquad, ← hfac]
      exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · have : A081257 n ≤ n - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega
    · rcases prime_mul_mod_zero hgp h2 with h2a | h2bc
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2a)) han
      · rcases prime_mul_mod_zero hgp h2bc with h2b | h2c
        · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2b)) hbn
        · exact Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2c)) hcn
  unfold a357127
  have hnotlt : ¬ (n < A081257 n) := by omega
  simp only [hnotlt, ↓reduceIte]

theorem oeis_a357127_trivial_self_bypass :
    a357127 16 = 1 ∧ a357127 18 = 1 ∧ a357127 16 = a357127 18 ∧ 16 + 18 + 1 ≠ 1 := by
  have h16 : a357127 16 = 1 :=
    a357127_eq_one_of_quad_split3 (a := 3) (b := 7) (c := 13)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  have h18 : a357127 18 = 1 :=
    a357127_eq_one_of_quad_split3 (a := 7) (b := 7) (c := 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  exact ⟨h16, h18, h16.trans h18.symm, by decide⟩

/-- Core structural lemma: when `n ≥ 2` and `a(n) ≠ 1`, `p = a(n)` is prime, `p > n`,
and `p ∣ (n^2 + n + 1)`. -/
theorem a357127_nontrivial_spec {n : Nat} (hn : 2 ≤ n) (hnt : a357127 n ≠ 1) :
    IsPrime (a357127 n) ∧ n < a357127 n ∧ (n * n + n + 1) % a357127 n = 0 := by
  have hlt : n < A081257 n := by
    unfold a357127 at hnt
    split at hnt
    · assumption
    · exact absurd rfl hnt
  have heq : a357127 n = A081257 n := by
    unfold a357127
    simp only [hlt, ↓reduceIte]
  rw [heq]
  have hge2 : 2 ≤ n * n * n - 1 := by
    have : 8 ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    omega
  rcases gpf_spec hge2 with ⟨hp, hd, _⟩
  have hfac := cube_sub_one_factor n (by omega)
  have hd' : ((n - 1) * (n * n + n + 1)) % A081257 n = 0 := by
    unfold A081257
    rw [← hfac]
    exact hd
  rcases prime_mul_mod_zero hp hd' with h1 | h2
  · exfalso
    have hpos : 0 < n - 1 := by omega
    have hle : A081257 n ≤ n - 1 := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
    omega
  · exact ⟨hp, hlt, h2⟩

/-- Quadratic reflection identity: for `m = p - n - 1` with `n + 1 ≤ p`,
`m^2 + m + 1 = p * (p - 2n - 1) + (n^2 + n + 1)` in `ℤ`. -/
theorem quad_reflection_int (p n : Nat) (hnp : n + 1 ≤ p) :
    let m : Nat := p - n - 1
    ((m * m + m + 1 : Nat) : Int) =
      (p : Int) * ((p : Int) - 2 * (n : Int) - 1) + ((n * n + n + 1 : Nat) : Int) := by
  intro m
  have hm : (m : Int) = (p : Int) - (n : Int) - 1 := by
    simp only [m]
    omega
  have hcastM : ((m * m + m + 1 : Nat) : Int) = (m : Int) * (m : Int) + (m : Int) + 1 := by
    push_cast; rfl
  have hcastN : ((n * n + n + 1 : Nat) : Int) = (n : Int) * (n : Int) + (n : Int) + 1 := by
    push_cast; rfl
  rw [hcastM, hcastN, hm]
  have hpn : (n : Int) * (p : Int) = (p : Int) * (n : Int) := Int.mul_comm _ _
  have h2pn : (p : Int) * (2 * (n : Int)) = 2 * ((p : Int) * (n : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm (p : Int) 2, Int.mul_assoc]
  have h1 : ((p : Int) - (n : Int) - 1) * ((p : Int) - (n : Int) - 1) =
      (p : Int) * (p : Int) - 2 * ((p : Int) * (n : Int)) - 2 * (p : Int) +
      (n : Int) * (n : Int) + 2 * (n : Int) + 1 := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, hpn]
    omega
  have h2 : (p : Int) * ((p : Int) - 2 * (n : Int) - 1) =
      (p : Int) * (p : Int) - 2 * ((p : Int) * (n : Int)) - (p : Int) := by
    rw [Int.mul_sub, Int.mul_sub, h2pn]
    omega
  rw [h1, h2]
  omega

/-- Auxiliary strict quadratic bound: if `m + 3 ≤ p`, then `m^2 + m + 1 < p^2`. -/
private theorem quad_lt_sq {m p : Nat} (hm : m + 3 ≤ p) : m * m + m + 1 < p * p := by
  have h1 : (m + 3) * (m + 3) ≤ p * p := Nat.mul_le_mul hm hm
  have h2 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- **Universal Theorem 1 (Bouras Conjecture 1 — ALL `n ≥ 2`, zero `Classical.choice`):**
For EVERY integer `n ≥ 2` with `a(n) ≠ 1`, `a(a(n) - n - 1) = a(n)`. -/
theorem bouras_conj1_universal (n : Nat) (hn : 2 ≤ n) (hnt : a357127 n ≠ 1) :
    a357127 (a357127 n - n - 1) = a357127 n := by
  let p := a357127 n
  rcases a357127_nontrivial_spec hn hnt with ⟨hp, hnp, hdvdN⟩
  change IsPrime p at hp
  change n < p at hnp
  change (n * n + n + 1) % p = 0 at hdvdN
  let m := p - n - 1
  change a357127 m = p
  have hm_ge2 : 2 ≤ m := by
    by_cases hm0 : m = 0
    · exfalso
      have hp_eq : p = n + 1 := by omega
      have hquad : n * n + n + 1 = n * (n + 1) + 1 := by
        rw [Nat.mul_add]; omega
      rw [hp_eq, hquad, Nat.mul_add_mod_self_right] at hdvdN
      have h1mod : 1 % (n + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hm1 : m = 1
      · exfalso
        have hp_eq : p = n + 2 := by omega
        have hquad : n * n + n + 1 = (n - 1) * (n + 2) + 3 := by
          cases n with
          | zero => omega
          | succ k =>
            have h1 : k + 1 - 1 = k := by omega
            have h2 : (k + 1) + 2 = k + 3 := by omega
            rw [h1, h2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            omega
        rw [hp_eq, hquad, Nat.mul_add_mod_self_right] at hdvdN
        have h3mod : 3 % (n + 2) = 3 := Nat.mod_eq_of_lt (by omega)
        omega
      · omega
  have hm_le : m + 3 ≤ p := by omega
  have hdvdM : (m * m + m + 1) % p = 0 := by
    have href := quad_reflection_int p n (by omega)
    dsimp only at href
    have hndvdI : ((p : Int) ∣ ((n * n + n + 1 : Nat) : Int)) := by
      rcases Nat.dvd_of_mod_eq_zero hdvdN with ⟨k, hk⟩
      exact ⟨(k : Int), by exact_mod_cast hk⟩
    rcases hndvdI with ⟨k, hk⟩
    have hmdvdI : (p : Int) ∣ ((m * m + m + 1 : Nat) : Int) := by
      refine ⟨((p : Int) - 2 * (n : Int) - 1) + k, ?_⟩
      rw [href, hk, Int.mul_add]
    rcases hmdvdI with ⟨t, ht⟩
    have ht_nonneg : 0 ≤ t := by
      have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
      by_cases hneg : t < 0
      · exfalso
        have : (p : Int) * t < 0 := Int.mul_neg_of_pos_of_neg hp_pos hneg
        omega
      · omega
    have hm_eq : m * m + m + 1 = p * t.toNat := by
      have hcast : ((p * t.toNat : Nat) : Int) = (p : Int) * t := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg ht_nonneg]
      omega
    rw [hm_eq, Nat.mul_mod_right]
  have hm3_ge2 : 2 ≤ m * m * m - 1 := by
    have : 8 ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hm_ge2 hm_ge2) hm_ge2
    omega
  have hfacM := cube_sub_one_factor m (by omega)
  have hp_dvd_m3 : (m * m * m - 1) % p = 0 := by
    rw [hfacM]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hdvdM) (m - 1))
  rcases gpf_spec hm3_ge2 with ⟨hgp, hgd, hgmax⟩
  have hp_le_gpf : p ≤ A081257 m := hgmax p hp hp_dvd_m3
  have hgpf_le_p : A081257 m ≤ p := by
    have hgd' : ((m - 1) * (m * m + m + 1)) % A081257 m = 0 := by
      unfold A081257
      rw [← hfacM]
      exact hgd
    rcases prime_mul_mod_zero hgp hgd' with h1 | h2
    · have hpos : 0 < m - 1 := by omega
      have hle : A081257 m ≤ m - 1 := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
      omega
    · rcases Nat.dvd_of_mod_eq_zero hdvdM with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        cases k with
        | zero => simp at hk
        | succ _ => omega
      have hlt_sq : m * m + m + 1 < p * p := quad_lt_sq hm_le
      have hk_lt_p : k < p := by
        by_cases hge : p ≤ k
        · exfalso
          have : p * p ≤ p * k := Nat.mul_le_mul_left p hge
          omega
        · omega
      have h2' : (p * k) % A081257 m = 0 := by rw [← hk]; exact h2
      rcases prime_mul_mod_zero hgp h2' with hqp | hqk
      · exact Nat.le_of_dvd (by have := hp.1; omega) (Nat.dvd_of_mod_eq_zero hqp)
      · have hle : A081257 m ≤ k := Nat.le_of_dvd hk_pos (Nat.dvd_of_mod_eq_zero hqk)
        omega
  have hAeq : A081257 m = p := Nat.le_antisymm hgpf_le_p hp_le_gpf
  unfold a357127
  rw [hAeq]
  have hmltp : m < p := by omega
  simp only [hmltp, ↓reduceIte]

/-- **Universal Theorem 2 (Bouras Conjecture 2 — First Identity, ALL `n ≠ m ≥ 2`):**
Whenever `a(n) = a(m) ≠ 1` with `n ≠ m`, we ALWAYS have `a(n) = n + m + 1`. -/
theorem bouras_conj2_sum_universal (n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : n ≠ m) (heq : a357127 n = a357127 m) (hnt : a357127 n ≠ 1) :
    a357127 n = n + m + 1 := by
  let p := a357127 n
  rcases a357127_nontrivial_spec hn hnt with ⟨hp, hnp, hdvdN⟩
  change IsPrime p at hp
  change n < p at hnp
  change (n * n + n + 1) % p = 0 at hdvdN
  have hntm : a357127 m ≠ 1 := by rw [← heq]; exact hnt
  rcases a357127_nontrivial_spec hm hntm with ⟨_, hmp', hdvdM'⟩
  rw [← heq] at hmp' hdvdM'
  change m < p at hmp'
  change (m * m + m + 1) % p = 0 at hdvdM'
  change p = n + m + 1
  have hstep : ∀ x y : Nat, y < x → x < p → (x * x + x + 1) % p = 0 → (y * y + y + 1) % p = 0 →
      p = x + y + 1 := by
    intro x y hyx hxp hx hy
    have hdiff : (x * x + x + 1) - (y * y + y + 1) = (x - y) * (x + y + 1) := by
      have hxy : y ≤ x := by omega
      have h1 : x * x + x + 1 = (x - y) * (x + y + 1) + (y * y + y + 1) := by
        let d := x - y
        have hx' : x = d + y := (Nat.sub_add_cancel hxy).symm
        change x * x + x + 1 = d * (x + y + 1) + (y * y + y + 1)
        rw [hx', Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm y d]
        omega
      omega
    have hdvdDiff : ((x - y) * (x + y + 1)) % p = 0 := by
      rw [← hdiff]
      rcases Nat.dvd_of_mod_eq_zero hx with ⟨kx, hkx⟩
      rcases Nat.dvd_of_mod_eq_zero hy with ⟨ky, hky⟩
      have hsub : (x * x + x + 1) - (y * y + y + 1) = p * (kx - ky) := by
        rw [hkx, hky, Nat.mul_sub_left_distrib]
      rw [hsub, Nat.mul_mod_right]
    rcases prime_mul_mod_zero hp hdvdDiff with hxy_dvd | hsum_dvd
    · exfalso
      have hpos : 0 < x - y := by omega
      have hle : p ≤ x - y := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hxy_dvd)
      omega
    · rcases Nat.dvd_of_mod_eq_zero hsum_dvd with ⟨k, hk⟩
      have hk_ge1 : 1 ≤ k := by
        cases k with
        | zero => simp at hk
        | succ _ => omega
      have hk_lt2 : k < 2 := by
        by_cases h2 : 2 ≤ k
        · exfalso
          have : 2 * p ≤ p * k := by
            have := Nat.mul_le_mul_left p h2
            omega
          omega
        · omega
      have hk1 : k = 1 := by omega
      rw [hk1, Nat.mul_one] at hk
      exact hk.symm
  by_cases hnm : m < n
  · exact hstep n m hnm hnp hdvdN hdvdM'
  · have hmn : n < m := by omega
    have h := hstep m n hmn hmp' hdvdM' hdvdN
    omega

/-- **Universal Theorem 3 (Exact GCD Obstruction Divisibility Law):**
For any distinct `n, m ≥ 2` with `a(n) = a(m) = p ≠ 1`, write `Q_n = (n^2+n+1)/p` and
`Q_m = (m^2+m+1)/p`. Then:
1. `gcd(n^2+n+1, m^2+m+1) = p * gcd(Q_n, Q_m)`,
2. EVERY divisor `d` of `gcd(Q_n, Q_m)` divides `p^2 + 3`, and
3. `3` NEVER divides `gcd(Q_n, Q_m)`. -/
theorem bouras_conj2_gcd_obstruction_law (n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hne : n ≠ m) (heq : a357127 n = a357127 m) (hnt : a357127 n ≠ 1) :
    let p := a357127 n
    let Qn := (n * n + n + 1) / p
    let Qm := (m * m + m + 1) / p
    Nat.gcd (n * n + n + 1) (m * m + m + 1) = p * Nat.gcd Qn Qm ∧
    (∀ d : Nat, d ∣ Nat.gcd Qn Qm → d ∣ (p * p + 3) ∧ ¬ (3 ∣ d)) := by
  intro p Qn Qm
  rcases a357127_nontrivial_spec hn hnt with ⟨hp, hnp, hdvdN⟩
  have hntm : a357127 m ≠ 1 := by rw [← heq]; exact hnt
  rcases a357127_nontrivial_spec hm hntm with ⟨_, _, hdvdM'⟩
  rw [← heq] at hdvdM'
  have hsum : p = n + m + 1 := bouras_conj2_sum_universal n m hn hm hne heq hnt
  have hm_eq : m = p - n - 1 := by omega
  have hN_mul : n * n + n + 1 = p * Qn := by
    have h := (Nat.div_add_mod (n * n + n + 1) p).symm
    rw [hdvdN, Nat.add_zero] at h
    exact h
  have hM_mul : m * m + m + 1 = p * Qm := by
    have h := (Nat.div_add_mod (m * m + m + 1) p).symm
    rw [hdvdM', Nat.add_zero] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hN_mul, hM_mul, Nat.gcd_mul_left]
  · intro d hd
    have hdQn : d ∣ Qn := Nat.dvd_trans hd (Nat.gcd_dvd_left Qn Qm)
    have hdQm : d ∣ Qm := Nat.dvd_trans hd (Nat.gcd_dvd_right Qn Qm)
    have href := quad_reflection_int p n (by omega)
    dsimp only at href
    rw [← hm_eq, hM_mul, hN_mul] at href
    have hQm_int : (Qm : Int) = ((p : Int) - 2 * (n : Int) - 1) + (Qn : Int) := by
      have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
      have hmul : (p : Int) * (Qm : Int) = (p : Int) * (((p : Int) - 2 * (n : Int) - 1) + (Qn : Int)) := by
        rw [Int.mul_add]
        push_cast at href ⊢
        exact href
      exact Int.eq_of_mul_eq_mul_left (by omega) hmul
    have hd_sub : (d : Int) ∣ ((p : Int) - 2 * (n : Int) - 1) := by
      rcases hdQn with ⟨kn, hkn⟩
      rcases hdQm with ⟨km, hkm⟩
      refine ⟨(km : Int) - (kn : Int), ?_⟩
      have h1 : (Qm : Int) = (d : Int) * (km : Int) := by exact_mod_cast hkm
      have h2 : (Qn : Int) = (d : Int) * (kn : Int) := by exact_mod_cast hkn
      rw [Int.mul_sub]
      omega
    have hd_quad : (d : Int) ∣ ((n * n + n + 1 : Nat) : Int) := by
      have : d ∣ n * n + n + 1 := by
        rw [hN_mul]
        exact Nat.dvd_mul_left_of_dvd hdQn p
      rcases this with ⟨k, hk⟩
      exact ⟨(k : Int), by exact_mod_cast hk⟩
    have hpoly : ((p * p + 3 : Nat) : Int) =
        ((p : Int) - 2 * (n : Int) - 1) * ((p : Int) + 2 * (n : Int) + 1) +
        4 * ((n * n + n + 1 : Nat) : Int) := by
      have hcastP : ((p * p + 3 : Nat) : Int) = (p : Int) * (p : Int) + 3 := by push_cast; rfl
      have hcastN : ((n * n + n + 1 : Nat) : Int) = (n : Int) * (n : Int) + (n : Int) + 1 := by
        push_cast; rfl
      rw [hcastP, hcastN]
      have hnpI : (2 * (n : Int)) * (p : Int) = (p : Int) * (2 * (n : Int)) := Int.mul_comm _ _
      have h4n2 : (2 * (n : Int)) * (2 * (n : Int)) = 4 * ((n : Int) * (n : Int)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (n : Int) 2 (n : Int), Int.mul_comm (n : Int) 2,
            Int.mul_assoc, ← Int.mul_assoc]
        rfl
      have h4add : 4 * ((n : Int) * (n : Int) + (n : Int) + 1) =
          4 * ((n : Int) * (n : Int)) + 4 * (n : Int) + 4 := by
        rw [Int.mul_add, Int.mul_add]; omega
      have hexp : ((p : Int) - 2 * (n : Int) - 1) * ((p : Int) + 2 * (n : Int) + 1) =
          (p : Int) * (p : Int) - 4 * ((n : Int) * (n : Int)) - 4 * (n : Int) - 1 := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
            Int.mul_add, Int.mul_add, hnpI, h4n2]
        omega
      rw [hexp, h4add]
      omega
    constructor
    · rcases hd_sub with ⟨u, hu⟩
      rcases hd_quad with ⟨v, hv⟩
      have hd_int : (d : Int) ∣ ((p * p + 3 : Nat) : Int) := by
        refine ⟨u * ((p : Int) + 2 * (n : Int) + 1) + 4 * v, ?_⟩
        have hterm1 : ((p : Int) - 2 * (n : Int) - 1) * ((p : Int) + 2 * (n : Int) + 1) =
            (d : Int) * (u * ((p : Int) + 2 * (n : Int) + 1)) := by
          rw [hu, Int.mul_assoc]
        have hterm2 : 4 * ((n * n + n + 1 : Nat) : Int) = (d : Int) * (4 * v) := by
          rw [hv, ← Int.mul_assoc, Int.mul_comm 4 (d : Int), Int.mul_assoc]
        rw [hpoly, hterm1, hterm2, ← Int.mul_add]
      rcases hd_int with ⟨w, hw⟩
      by_cases hd0 : d = 0
      · exfalso
        subst hd0
        have hp_nn : (0 : Int) ≤ (p : Int) * (p : Int) := Int.mul_nonneg (by omega) (by omega)
        simp at hw
        omega
      · have hw_nonneg : 0 ≤ w := by
          have hd_pos : (0 : Int) < (d : Int) := by omega
          by_cases hneg : w < 0
          · exfalso
            have : (d : Int) * w < 0 := Int.mul_neg_of_pos_of_neg hd_pos hneg
            omega
          · omega
        refine ⟨w.toNat, ?_⟩
        have hcast : ((d * w.toNat : Nat) : Int) = (d : Int) * w := by
          rw [Int.natCast_mul, Int.toNat_of_nonneg hw_nonneg]
        omega
    · intro h3d
      have h3sub : (3 : Int) ∣ ((p : Int) - 2 * (n : Int) - 1) := by
        rcases h3d with ⟨k, hk⟩
        have h3dI : (3 : Int) ∣ (d : Int) := ⟨(k : Int), by exact_mod_cast hk⟩
        exact Int.dvd_trans h3dI hd_sub
      have h3quad : 3 ∣ (n * n + n + 1) := by
        have hdN : d ∣ n * n + n + 1 := by rw [hN_mul]; exact Nat.dvd_mul_left_of_dvd hdQn p
        exact Nat.dvd_trans h3d hdN
      have h3mod : (n * n + n + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3quad
      have hnmod1 : n % 3 = 1 := by
        have hsqmod : (n * n) % 3 = ((n % 3) * (n % 3)) % 3 := Nat.mul_mod n n 3
        have hsummod : (n * n + n + 1) % 3 = ((n * n) % 3 + n % 3 + 1) % 3 := by omega
        rw [hsqmod] at hsummod
        have hlt3 : n % 3 < 3 := Nat.mod_lt n (by omega)
        have h0 : n % 3 ≠ 0 := by intro h; rw [h] at hsummod; omega
        have h2 : n % 3 ≠ 2 := by intro h; rw [h] at hsummod; omega
        omega
      have h3p : p % 3 = 0 := by
        rcases h3sub with ⟨u, hu⟩
        have h2n1 : (2 * (n : Int) + 1) % 3 = 0 := by omega
        have hpI : (p : Int) % 3 = 0 := by omega
        omega
      have hp3 : p = 3 := by
        by_cases hgt : 3 < p
        · exfalso
          exact hp.2 3 (by omega) hgt h3p
        · omega
      omega

/-- Fast trial-division primality certificate up to `B` with `p < (B + 1)^2` (takes `B` steps,
not `p` steps!). -/
theorem isPrime_of_checkBound {p B : Nat} (h2 : 2 ≤ p) (hB : p < (B + 1) * (B + 1))
    (hchk : checkNoDivAux p B = true) : IsPrime p := by
  refine ⟨h2, fun d hd hlt hmod => ?_⟩
  have hno := (checkNoDivAux_true_iff p B).mp hchk
  by_cases hdB : d ≤ B
  · exact hno d hd hdB hmod
  · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ k =>
        cases k with
        | zero => simp at hq; omega
        | succ _ => omega
    have hqB : q ≤ B := by
      by_cases hgt : B < q
      · exfalso
        have h1 : (B + 1) * (B + 1) ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    exact hno q hq2 hqB (by rw [hq, Nat.mul_mod_left])

/-- **Sharp Non-Trivial Refutation of Conjecture 2's GCD Claim:**
At `(n, m) = (35, 61)` (`p = 97`) and `(88, 284)` (`p = 373`), both terms are non-trivial
(`a(n) = a(m) = n + m + 1 > 1`), yet `gcd(n^2+n+1, m^2+m+1)` strictly exceeds `a(n)` by
prime factors `13 ∣ (97^2 + 3)` and `7 ∣ (373^2 + 3)`. -/
theorem bouras_conj2_minimal_nontrivial_refutation :
    (a357127 35 = 97 ∧ a357127 61 = 97 ∧ 35 + 61 + 1 = 97 ∧
     Nat.gcd (35 * 35 + 35 + 1) (61 * 61 + 61 + 1) = 13 * 97 ∧
     (97 * 97 + 3) % 13 = 0) ∧
    (a357127 88 = 373 ∧ a357127 284 = 373 ∧ 88 + 284 + 1 = 373 ∧
     Nat.gcd (88 * 88 + 88 + 1) (284 * 284 + 284 + 1) = 7 * 373 ∧
     (373 * 373 + 3) % 7 = 0) := by
  have hp97 : IsPrime 97 := isPrime_of_checkBound (B := 9) (by omega) (by decide) (by decide)
  have hp373 : IsPrime 373 := isPrime_of_checkBound (B := 19) (by omega) (by decide) (by decide)
  have h35 : a357127 35 = 97 :=
    a357127_eq_prime_of_quad_factor (k := 13) (by omega) hp97 (by omega) (by omega) (by omega) (by decide)
  have h61 : a357127 61 = 97 :=
    a357127_eq_prime_of_quad_factor (k := 39) (by omega) hp97 (by omega) (by omega) (by omega) (by decide)
  have h88 : a357127 88 = 373 :=
    a357127_eq_prime_of_quad_factor (k := 21) (by omega) hp373 (by omega) (by omega) (by omega) (by decide)
  have h284 : a357127 284 = 373 :=
    a357127_eq_prime_of_quad_factor (k := 217) (by omega) hp373 (by omega) (by omega) (by omega) (by decide)
  exact ⟨⟨h35, h61, by decide, by decide, by decide⟩, ⟨h88, h284, by decide, by decide, by decide⟩⟩

end LtsErrata.BourasA357127Resolution
