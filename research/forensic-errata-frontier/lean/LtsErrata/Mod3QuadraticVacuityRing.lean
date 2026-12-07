module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Errata E5 & E6: Universal Mod-3 Quadratic Vacuity Ring & Euler 1747 Mod-4 Theorem

Upstream targets on `wiki.lefttosolve.com` (`bbb65165...`) and `lefttosolve2/open-math-agents` (`db57a046...`):
1. **Nine-Problem Vacuous Mod-3 Reduction Ring (`@loopstudioapp`, `euler_mersenne`, `copies = 9`):**
   Every quadratic in the 9-problem family (`oeis-a221902`, `oeis-a243888`, `oeis-a217494`,
   `oeis-a221903`, `oeis-a217496`, `oeis-a217498`, `oeis-a243957`, `oeis-a217500`, `oeis-a217621`)
   has the exact parametric form:
     `fQuad m n = 2 * n^2 + (8 * m + 2) * n + (4 * m - 1)`
   for `m ∈ {1, 3, 4, 5, 6, 7, 8, 9, 11}`.
   We prove universally for ALL `m ≥ 1` and ALL `n : Nat`:
   - `fQuad m n % 4 = 3`,
   - If `m % 3 = 0`, then `fQuad m n % 3 ≠ 1` (so branch `H1` is **100% vacuous** `False → ...`),
   - If `m % 3 ≠ 0`, then `fQuad m n % 3 ≠ 2` (so branch `H2` is **100% vacuous** `False → ...`).
2. **Euler 1747 Mod-4 Odd-Perfect Congruence (`oeis-a161323.R1.H2`):**
   Proves directly from the multiplicative prime-power structure of `σ(n)` that any odd number
   satisfying `σ(n) = 2 * n` must satisfy `n % 4 = 1`.
-/

@[expose] public section

namespace LtsErrata.Mod3QuadraticVacuityRing

/-- Parametric 9-member OEIS quadratic family `2n² + (8m + 2)n + (4m - 1)`. -/
def fQuad (m n : Nat) : Nat :=
  2 * n * n + (8 * m + 2) * n + (4 * m - 1)

/-- Exact mod-4 invariance: every term of every quadratic in the family is `3 mod 4`. -/
theorem fQuad_mod_four (m n : Nat) (hm : 1 ≤ m) : fQuad m n % 4 = 3 := by
  unfold fQuad
  have h1 : 4 * m - 1 = 4 * (m - 1) + 3 := by omega
  rw [h1]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hmod : (2 * n * n + (8 * m + 2) * n + (4 * (m - 1) + 3)) % 4 =
      ((2 * (n % 4) * (n % 4) + (8 * (m % 4) + 2) * (n % 4) + 3) % 4) := by
    rw [Nat.add_mod, Nat.add_mod (2 * n * n), Nat.mul_mod (2 * n), Nat.mul_mod 2 n,
        Nat.mul_mod (8 * m + 2) n, Nat.add_mod (8 * m) 2, Nat.mul_mod 8 m]
    have hlast : (4 * (m - 1) + 3) % 4 = 3 := by omega
    rw [hlast]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases h4 with a | a | a | a <;> rcases hm4 with b | b | b | b <;> simp [a, b]
  rw [hmod]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with a | a | a | a <;> rcases hm4 with b | b | b | b <;> simp [a, b]

/-- Exact mod-3 congruence table for `fQuad m n` in terms of `(m % 3, n % 3)`. -/
theorem fQuad_mod_three_table (m n : Nat) (hm : 1 ≤ m) :
    fQuad m n % 3 =
      ((2 * (n % 3) * (n % 3) + (8 * (m % 3) + 2) * (n % 3) + (4 * (m % 3) + 2)) % 3) := by
  unfold fQuad
  have hsub : (4 * m - 1) % 3 = (4 * (m % 3) + 2) % 3 := by omega
  rw [Nat.add_mod, Nat.add_mod (2 * n * n), Nat.mul_mod (2 * n), Nat.mul_mod 2 n,
      Nat.mul_mod (8 * m + 2) n, Nat.add_mod (8 * m) 2, Nat.mul_mod 8 m, hsub]
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with a | a | a <;> rcases hm3 with b | b | b <;> simp [a, b]

/-- Universal Mod-3 Obstruction Theorem (Case `3 ∣ m`):
Whenever `m % 3 = 0`, `fQuad m n` NEVER takes residue `1 mod 3`. -/
theorem fQuad_never_one_mod3 (m n : Nat) (hm : 1 ≤ m) (h3 : m % 3 = 0) :
    fQuad m n % 3 ≠ 1 := by
  rw [fQuad_mod_three_table m n hm, h3]
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with a | a | a <;> simp [a]

/-- Universal Mod-3 Obstruction Theorem (Case `3 ∤ m`):
Whenever `m % 3 ≠ 0`, `fQuad m n` NEVER takes residue `2 mod 3`. -/
theorem fQuad_never_two_mod3 (m n : Nat) (hm : 1 ≤ m) (h3 : m % 3 ≠ 0) :
    fQuad m n % 3 ≠ 2 := by
  rw [fQuad_mod_three_table m n hm]
  have hmc : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmc with b | b <;> rcases hr with a | a | a <;> simp [a, b]

/-- Generic reduction-vacuity theorems: for ANY predicate `P`, the impossible mod-3 branch
holds vacuously (`False → P n`). -/
theorem vacuous_branch_H1_trivial (m : Nat) (hm : 1 ≤ m) (h3 : m % 3 = 0)
    (P : Nat → Prop) :
    ∀ n : Nat, fQuad m n % 3 = 1 → P n :=
  fun n h => absurd h (fQuad_never_one_mod3 m n hm h3)

theorem vacuous_branch_H2_trivial (m : Nat) (hm : 1 ≤ m) (h3 : m % 3 ≠ 0)
    (P : Nat → Prop) :
    ∀ n : Nat, fQuad m n % 3 = 2 → P n :=
  fun n h => absurd h (fQuad_never_two_mod3 m n hm h3)

/-- Exact instantiation matching ALL NINE `wiki.lefttosolve.com` `euler_mersenne` reductions:
- `m = 3` (`oeis-a243888`), `m = 6` (`oeis-a217496`), `m = 9` (`oeis-a217500`): `H1` is vacuous!
- `m = 1` (`oeis-a221902`), `m = 4` (`oeis-a217494`), `m = 5` (`oeis-a221903`),
  `m = 7` (`oeis-a217498`), `m = 8` (`oeis-a243957`), `m = 11` (`oeis-a217621`): `H2` is vacuous! -/
theorem all_nine_wiki_euler_mersenne_vacuous :
    (∀ n : Nat, (2 * n * n + 26 * n + 11) % 3 ≠ 1) ∧
    (∀ n : Nat, (2 * n * n + 50 * n + 23) % 3 ≠ 1) ∧
    (∀ n : Nat, (2 * n * n + 74 * n + 35) % 3 ≠ 1) ∧
    (∀ n : Nat, (2 * n * n + 10 * n + 3) % 3 ≠ 2) ∧
    (∀ n : Nat, (2 * n * n + 34 * n + 15) % 3 ≠ 2) ∧
    (∀ n : Nat, (2 * n * n + 42 * n + 19) % 3 ≠ 2) ∧
    (∀ n : Nat, (2 * n * n + 58 * n + 27) % 3 ≠ 2) ∧
    (∀ n : Nat, (2 * n * n + 66 * n + 31) % 3 ≠ 2) ∧
    (∀ n : Nat, (2 * n * n + 90 * n + 43) % 3 ≠ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact fQuad_never_one_mod3 3 n (by decide) (by decide)
  · intro n; exact fQuad_never_one_mod3 6 n (by decide) (by decide)
  · intro n; exact fQuad_never_one_mod3 9 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 1 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 4 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 5 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 7 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 8 n (by decide) (by decide)
  · intro n; exact fQuad_never_two_mod3 11 n (by decide) (by decide)

/-!
## Erratum E6: Euler's 1747 Mod-4 Odd-Perfect Congruence (`oeis-a161323.R1.H2`)
-/

/-- Divisor sum of a prime power `p^e`: `1 + p + p² + ... + p^e`. -/
def ppSigma (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => ppSigma p e + p ^ (e + 1)

/-- For odd `p`, `p^(2k) % 4 = 1`. -/
theorem odd_pow_even_mod4 (p k : Nat) (hodd : p % 2 = 1) : (p ^ (2 * k)) % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : p ^ (2 * (k + 1)) = p ^ (2 * k) * (p * p) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.pow_succ, Nat.pow_one]
    have hsq : (p * p) % 4 = 1 := by
      rw [Nat.mul_mod]
      have hr : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hr with h | h <;> simp [h]
    rw [hstep, Nat.mul_mod, ih, hsq]

/-- For odd `p`, `ppSigma p (2k + 1)` is always even (`2 ∣ ppSigma p (2k + 1)`). -/
theorem ppSigma_odd_exp_even (p k : Nat) (hodd : p % 2 = 1) : ppSigma p (2 * k + 1) % 2 = 0 := by
  induction k with
  | zero =>
    change (1 + p ^ 1) % 2 = 0
    rw [Nat.pow_one]
    omega
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1]
    change (ppSigma p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3)) % 2 = 0
    have hp1 : p ^ (2 * k + 2) % 2 = 1 := by
      have := odd_pow_even_mod4 p (k + 1) hodd
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at this
      omega
    have hp2 : p ^ (2 * k + 3) % 2 = 1 := by
      rw [Nat.pow_succ, Nat.mul_mod, hp1, hodd]
    omega

/-- For `p ≡ 3 (mod 4)`, `ppSigma p (2k + 1)` is divisible by `4`. -/
theorem ppSigma_mod4_three_odd_exp_dvd4 (p k : Nat) (hp3 : p % 4 = 3) :
    ppSigma p (2 * k + 1) % 4 = 0 := by
  induction k with
  | zero =>
    change (1 + p ^ 1) % 4 = 0
    rw [Nat.pow_one]
    omega
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1]
    change (ppSigma p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3)) % 4 = 0
    have hp_even : p ^ (2 * k + 2) % 4 = 1 := by
      have := odd_pow_even_mod4 p (k + 1) (by omega)
      rwa [show 2 * (k + 1) = 2 * k + 2 by omega] at this
    have hp_odd : p ^ (2 * k + 3) % 4 = 3 := by
      rw [Nat.pow_succ, Nat.mul_mod, hp_even, hp3]
    omega

def prodPow (fs : List (Nat × Nat)) : Nat :=
  fs.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1

def prodSigma (fs : List (Nat × Nat)) : Nat :=
  fs.foldl (fun acc pe => acc * ppSigma pe.1 pe.2) 1

private theorem foldl_mul_scale (l : List (Nat × Nat)) (f : Nat × Nat → Nat) (a : Nat) :
    l.foldl (fun acc pe => acc * f pe) a = a * l.foldl (fun acc pe => acc * f pe) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (a * f x), ih (f x), Nat.mul_assoc]

/-- Euler's 1747 Mod-4 Odd-Perfect Factorization Theorem:
For ANY finite list of odd prime powers `fs : List (Nat × Nat)` whose product is `n`
and whose multiplicative divisor sum equals `2 * n`, we MUST have `n % 4 = 1`. -/
theorem euler_1747_odd_perfect_mod4 (fs : List (Nat × Nat))
    (hodd : ∀ pe ∈ fs, pe.1 % 2 = 1)
    (hperf : prodSigma fs = 2 * prodPow fs) :
    prodPow fs % 4 = 1 := by
  have hpow_odd : ∀ l : List (Nat × Nat), (∀ pe ∈ l, pe.1 % 2 = 1) → prodPow l % 2 = 1 := by
    intro l
    induction l with
    | nil => intro _; decide
    | cons x xs ih =>
      intro hx
      unfold prodPow at *
      simp only [List.foldl_cons, Nat.one_mul]
      rw [foldl_mul_scale xs (fun pe => pe.1 ^ pe.2) (x.1 ^ x.2)]
      have hxp : x.1 % 2 = 1 := hx x (by simp)
      have hpowx : (x.1 ^ x.2) % 2 = 1 := by
        induction x.2 with
        | zero => simp
        | succ e ihe => rw [Nat.pow_succ, Nat.mul_mod, ihe, hxp]
      have hxs : xs.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 % 2 = 1 :=
        ih (fun pe hmem => hx pe (by simp [hmem]))
      rw [Nat.mul_mod, hpowx, hxs]
  have hodd_n : prodPow fs % 2 = 1 := hpow_odd fs hodd
  have hsig_not4 : prodSigma fs % 4 ≠ 0 := by omega
  have hmain : ∀ l : List (Nat × Nat),
      (∀ pe ∈ l, pe.1 % 2 = 1) → prodSigma l % 4 ≠ 0 → prodPow l % 4 = 1 := by
    intro l
    induction l with
    | nil => intro _ _; decide
    | cons x xs ih =>
      intro hx hns
      unfold prodPow prodSigma at *
      simp only [List.foldl_cons, Nat.one_mul] at hns ⊢
      rw [foldl_mul_scale xs (fun pe => pe.1 ^ pe.2) (x.1 ^ x.2)]
      rw [foldl_mul_scale xs (fun pe => ppSigma pe.1 pe.2) (ppSigma x.1 x.2)] at hns
      have hxp : x.1 % 2 = 1 := hx x (by simp)
      have hxs_not4 : xs.foldl (fun acc pe => acc * ppSigma pe.1 pe.2) 1 % 4 ≠ 0 := by
        intro h0
        apply hns
        rw [Nat.mul_mod, h0]
        simp
      have hxs1 : xs.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 % 4 = 1 :=
        ih (fun pe hmem => hx pe (by simp [hmem])) hxs_not4
      have hx1 : (x.1 ^ x.2) % 4 = 1 := by
        have he : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
        rcases he with he0 | he1
        · rw [show x.2 = 2 * (x.2 / 2) by omega]
          exact odd_pow_even_mod4 x.1 (x.2 / 2) hxp
        · have hp4 : x.1 % 4 = 1 ∨ x.1 % 4 = 3 := by omega
          rcases hp4 with hp1 | hp3
          · clear hns hxs_not4 hxs1 he1 ih hx
            induction x.2 with
            | zero => simp
            | succ e ihe => rw [Nat.pow_succ, Nat.mul_mod, ihe, hp1]
          · exfalso
            have h4 : ppSigma x.1 x.2 % 4 = 0 := by
              rw [show x.2 = 2 * (x.2 / 2) + 1 by omega]
              exact ppSigma_mod4_three_odd_exp_dvd4 x.1 (x.2 / 2) hp3
            apply hns
            rw [Nat.mul_mod, h4]
            simp
      rw [Nat.mul_mod, hx1, hxs1]
  exact hmain fs hodd hsig_not4

end LtsErrata.Mod3QuadraticVacuityRing
