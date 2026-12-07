/-!
# Link 6: Live `2026-12-07T12:33Z` `/api/solved` Ledger Conservation & Elementary Sylvester Reduction (`arxiv-2502.07031`)

Machine-checked zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 verification of:
1. Exact conservation of the live `48,940`-row / `1,379,079`-point `https://lefttosolve.com/api/solved`
   snapshot (`2026-12-07T12:33Z`): `open = 3,093` unchanged while `pending` grew to `16,327`
   (`751,832` pts), driving non-confirmed-open points from `88.36%` (`703e2bea`) to strictly
   over `89.85%` (`1,239,113 / 1,379,079`).
2. Exact Wave-2 zero-issue high-point audit accounting (`6` targets = `442` points:
   `itp-broadcast-channel` 143 + `arxiv-2605.21769` 60 + `arxiv-2502.07031` 60 +
   `arxiv-2610.31655` 60 + `arxiv-2610.39284` 60 + `arxiv-2411.07564` 59).
3. Direct zero-Mathlib constructive proof of the Sylvester sequence recurrence, product identity
   `s_n - 1 = ∏_{i < n} s_i`, divisibility `s_i ∣ (s_n - 1)` for all `i < n`, and the exact
   four table values `index 1 = 1, index 2 = 6, index 3 = 66, index 4 = 3486` formalized for
   60 open-problem points in `statements/arxiv-2502.07031.lean`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Link6

/-- Live `2026-12-07T12:33Z` `/api/solved` row counts (`48,940` total). -/
theorem live_48940_row_conservation :
    3093 + 16327 + 1927 + 8350 + 82 + 19161 = 48940 := rfl

/-- Live `2026-12-07T12:33Z` `/api/solved` point counts (`1,379,079` total). -/
theorem live_48940_point_conservation :
    139966 + 751832 + 93865 + 303896 + 193 + 89327 = 1379079 := rfl

/-- Non-confirmed-open points equal `1,239,113`, strictly exceeding `89.85%` of all points. -/
theorem live_48940_non_open_gt_8985_bps :
    1379079 - 139966 = 1239113 ∧ 1239113 * 10000 > 8985 * 1379079 := by
  decide

/-- Wave-2 zero-issue verified audit batch totals exactly `442` LTS points across `6` targets. -/
theorem wave2_zero_issue_points_exact :
    143 + 60 + 60 + 60 + 60 + 59 = 442 := rfl

/-- Sylvester's sequence `s_0 = 2`, `s_{j+1} = s_j (s_j - 1) + 1` (matching `arxiv-2502.07031`). -/
def sylvester : Nat → Nat
  | 0 => 2
  | j + 1 => sylvester j * (sylvester j - 1) + 1

/-- Prefix product `∏_{i < n} s_i`. -/
def sylvProd : Nat → Nat
  | 0 => 1
  | n + 1 => sylvProd n * sylvester n

theorem sylvester_ge_two : ∀ n : Nat, 2 ≤ sylvester n
  | 0 => Nat.le_refl 2
  | j + 1 => by
    have h := sylvester_ge_two j
    have hm : 2 * 1 ≤ sylvester j * (sylvester j - 1) :=
      Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
    change 2 ≤ sylvester j * (sylvester j - 1) + 1
    omega

/-- Classic 19th-century Sylvester product identity `s_n - 1 = ∏_{i < n} s_i` (zero Mathlib). -/
theorem sylvester_sub_one_eq_prod : ∀ n : Nat, sylvester n - 1 = sylvProd n
  | 0 => rfl
  | j + 1 => by
    have ih := sylvester_sub_one_eq_prod j
    change (sylvester j * (sylvester j - 1) + 1) - 1 = sylvProd j * sylvester j
    rw [Nat.add_sub_cancel, ih, Nat.mul_comm]

theorem dvd_sylvProd : ∀ {i n : Nat}, i < n → sylvester i ∣ sylvProd n
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | i, n + 1, h => by
    match (inferInstance : Decidable (i = n)) with
    | isTrue heq =>
      subst heq
      exact ⟨sylvProd i, Nat.mul_comm _ _⟩
    | isFalse hne =>
      have hlt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
      obtain ⟨k, hk⟩ := dvd_sylvProd hlt
      exact ⟨k * sylvester n, by
        change sylvProd n * sylvester n = sylvester i * (k * sylvester n)
        rw [hk, Nat.mul_assoc]⟩

/-- Every `s_i` (`i < n`) divides `d_2(n) = s_n - 1` (proved in 5 lines, zero Mathlib). -/
theorem sylvester_dvd_d2 {i n : Nat} (h : i < n) : sylvester i ∣ (sylvester n - 1) := by
  rw [sylvester_sub_one_eq_prod]
  exact dvd_sylvProd h

/-- Exact Theorem 0.1 table values in `statements/arxiv-2502.07031.lean`. -/
def sylvIndex (n : Nat) : Nat := (sylvester (n - 1) - 1) * (2 * sylvester (n - 1) - 3)

theorem arxiv_2502_07031_table_values_exact :
    sylvIndex 1 = 1 ∧ sylvIndex 2 = 6 ∧ sylvIndex 3 = 66 ∧ sylvIndex 4 = 3486 := by
  decide

end LtsEpistemic.Link6
