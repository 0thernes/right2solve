import OMAStatements.S_oeis_a298076

/-!
Prepared positive-base drop-in for `tools/check.sh` on `oeis-a298076`.

Lean pin: `leanprover/lean4:v4.33.1` (see `../lean-toolchain`).
Replaces the live negative-base sign-flip witness (`b = -2, n = 4`) with the
minimal positive-base cyclotomic counterexample `(b = 12, n = 12)`:
- `12^12 % 12 = 12 % 12` (weak Fermat pseudoprime),
- prime divisors of `12` are `2` (`(12^2-1)/11 = 13`, prime `≡ 1 mod 12`) and
  `3` (`(12^3-1)/11 = 157`, prime `≡ 1 mod 12`),
- yet `5 ∣ (12^12 - 1)/11` via `Phi_4(12) = 145` with `5 % 12 = 5 ≠ 1`.

Matches `LtsErrata.OrdowskiA298076Resolution.ordowski_positive_base_refutation_12_12`.
This file was not elaborated against `OMAStatements` in right2solve CI.
Do not treat it as a passed `tools/check.sh` run.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298076.main) := by
  intro h
  have hiff := h 12 (by decide) 12 (by decide) (by decide)
  have hrhs : (12 : ℤ).natAbs ^ 12 % 12 = (12 : ℤ).natAbs % 12 ∧
      ∀ p : ℕ, p.Prime → p ∣ 12 →
        ∀ q : ℕ, q.Prime → q ∣ (((12 : ℤ) ^ p - 1) / (12 - 1)).natAbs → q % 12 = 1 := by
    refine ⟨by decide, ?_⟩
    intro p hp hpd q hq hqd
    have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hpd
    interval_cases p
    · have h13 : (((12 : ℤ) ^ 2 - 1) / (12 - 1)).natAbs = 13 := by decide
      rw [h13] at hqd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).1 hqd with rfl | rfl
      · exact False.elim (hq.ne_one rfl)
      · decide
    · have h157 : (((12 : ℤ) ^ 3 - 1) / (12 - 1)).natAbs = 157 := by decide
      rw [h157] at hqd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 157)).1 hqd with rfl | rfl
      · exact False.elim (hq.ne_one rfl)
      · decide
    all_goals simp_all [Nat.Prime]
  have h5 := hiff.2 hrhs 5 (by decide)
  norm_num at h5
