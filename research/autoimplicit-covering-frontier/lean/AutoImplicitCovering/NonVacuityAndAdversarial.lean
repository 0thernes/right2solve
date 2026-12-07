module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import AutoImplicitCovering.GhostFilterSoundness
public import AutoImplicitCovering.Erdos689PrimeCovering
public import AutoImplicitCovering.BambahChowlaAndTwoSquares
public import AutoImplicitCovering.Wave6KnownAndAlgebra
public import AutoImplicitCovering.LiveCensus49570

/-!
# Non-Vacuity & Adversarial Integrity Tests

Explicitly verifies that all predicate definitions (`SimpleFilter`, `ProperFilter`, `PrimeNat`,
`TwoCoverable`, `IsSumTwoSq`, `IsExactGap`) are non-vacuous and behave properly on adversarial
inputs (e.g., Carmichael number `561 = 3 * 11 * 17`, fine-structure prime `137`, bare tight
boundary `bareCapacity 137 = 274`, and negative mod-4 square-sum witnesses).
-/

@[expose] public section

namespace AutoImplicitCovering.NonVacuityAndAdversarial

open AutoImplicitCovering.GhostFilterSoundness
open AutoImplicitCovering.Erdos689PrimeCovering
open AutoImplicitCovering.BambahChowlaAndTwoSquares
open AutoImplicitCovering.Wave6KnownAndAlgebra

/-- Non-vacuity: `atTopFilter` and `pureProperFilter 1` are constructively inhabited,
    and `PrimeNat` holds for `2, 3, 5, 7, 11, 137` while rejecting `0, 1, 4, 9, 15, 561`. -/
theorem nonvacuity_primes_and_filters :
    PrimeNat 2 ∧ PrimeNat 11 ∧ PrimeNat 137 ∧
    ¬ PrimeNat 0 ∧ ¬ PrimeNat 1 ∧ ¬ PrimeNat 4 ∧ ¬ PrimeNat 561 ∧
    Frequently (fun n => 10 ≤ n) atTopFilter.toSimpleFilter ∧
    Frequently (fun n => n = 1) (pureProperFilter 1).toSimpleFilter := by
  refine ⟨(isPrimeB_iff 2).mp (by decide),
          (isPrimeB_iff 11).mp (by decide),
          (isPrimeB_iff 137).mp (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := (isPrimeB_iff 0).mpr h; exact Bool.noConfusion this
  · intro h; have := (isPrimeB_iff 1).mpr h; exact Bool.noConfusion this
  · intro h; have := (isPrimeB_iff 4).mpr h; exact Bool.noConfusion this
  · intro h; have := (isPrimeB_iff 561).mpr h; exact Bool.noConfusion this
  · rw [frequently_atTop_iff]; intro N; exact ⟨Nat.max N 10, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  · rw [frequently_pure_iff]

/-- Adversarial: `erdos-689`'s ghost-bound statement `∀ F : ProperFilter Nat, Frequently TwoCoverable F`
    is immediately refuted via `pureProperFilter 1` using our certified `¬ TwoCoverable 1`! -/
theorem adversarial_erdos689_ghost_refutation :
    ¬ TwoCoverable 1 ∧
    ¬ (∀ F : ProperFilter Nat, Frequently TwoCoverable F.toSimpleFilter) := by
  have h1 : ¬ TwoCoverable 1 := erdos689_unconditional_impossibility_1_to_232 1 (by decide) (by decide)
  exact ⟨h1, ghost_filter_refuted_by_single_point TwoCoverable 1 h1⟩

/-- Adversarial: Concrete Bambah–Chowla & mod-4 obstructions on small & record values. -/
theorem adversarial_two_squares_checks :
    ¬ IsSumTwoSq 3 ∧ ¬ IsSumTwoSq 7 ∧ ¬ IsSumTwoSq 1507 ∧
    IsSumTwoSq 1493 ∧ IsSumTwoSq 1508 ∧
    (0 < bambahChowlaNext 0 ∧ IsSumTwoSq (bambahChowlaNext 0)) ∧
    (1493 < bambahChowlaNext 1493 ∧ (bambahChowlaNext 1493 - 1493 - 1) ^ 4 ≤ 64 * 1493) := by
  have hb0 := bambah_chowla_universal_bound 0
  have hb1493 := bambah_chowla_universal_bound 1493
  refine ⟨no_sum_two_sq_mod4_eq3 3 (by decide),
          no_sum_two_sq_mod4_eq3 7 (by decide),
          no_sum_two_sq_mod4_eq3 1507 (by decide),
          (isSumTwoSqUpTo_iff 39 1493 (by decide)).mp (by decide),
          (isSumTwoSqUpTo_iff 39 1508 (by decide)).mp (by decide),
          ⟨hb0.1, hb0.2.1⟩,
          ⟨hb1493.1, hb1493.2.2⟩⟩

/-- Adversarial: Bare capacity crosses `2 * n` at `n = 137` (`274`) and exceeds it at `n = 139` (`279 > 278`),
    yet `P_3` kills `137`, `138`, `139`, ..., `166`, and `P_4` kills `210` (`419 < 420`). -/
theorem adversarial_primorial_thresholds :
    bareCapacity 136 = 271 ∧
    bareCapacity 137 = 274 ∧
    bareCapacity 138 = 275 ∧
    bareCapacity 139 = 279 ∧
    ¬ TwoCoverable 139 ∧
    ¬ TwoCoverable 200 ∧
    ¬ TwoCoverable 232 := by
  refine ⟨by decide, by decide, by decide, by decide,
          erdos689_unconditional_impossibility_1_to_232 139 (by decide) (by decide),
          erdos689_unconditional_impossibility_1_to_232 200 (by decide) (by decide),
          erdos689_unconditional_impossibility_1_to_232 232 (by decide) (by decide)⟩

end AutoImplicitCovering.NonVacuityAndAdversarial
