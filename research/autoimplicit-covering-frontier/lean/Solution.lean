module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import AutoImplicitCovering

/-!
# Verified Solution (`Solution.lean`)

Zero-`sorry`, zero-Mathlib, zero-`Classical.choice` proofs matching `Challenge.lean` verbatim.
-/

@[expose] public section

namespace AutoImplicitCovering.Solution

open AutoImplicitCovering.GhostFilterSoundness
open AutoImplicitCovering.Erdos689PrimeCovering
open AutoImplicitCovering.BambahChowlaAndTwoSquares
open AutoImplicitCovering.Wave6KnownAndAlgebra
open AutoImplicitCovering.LiveCensus49570

theorem target_link1_ghost_filter_soundness :
    (∀ P : Nat → Prop, ¬ (∀ F : SimpleFilter Nat, Frequently P F)) ∧
    (∀ P : Nat → Prop, (∀ F : ProperFilter Nat, Frequently P F.toSimpleFilter) ↔ (∀ n : Nat, P n)) ∧
    (∀ k : Nat, 1 ≤ k →
      Frequently (fun n => k ≤ n) atTopFilter.toSimpleFilter ∧
      ¬ (∀ F : ProperFilter Nat, Frequently (fun n => k ≤ n) F.toSimpleFilter)) ∧
    (admitsGhostBinder ltsCheckShConfig true = true ∧
      isGhostBinderSafe repairedCheckShConfig) :=
  ⟨unrestricted_ghost_filter_always_false,
   proper_ghost_filter_collapses_to_universal,
   atTop_strictly_weaker_than_ghost_filter,
   ⟨lts_check_sh_ghost_vulnerability_and_repair.1,
    lts_check_sh_ghost_vulnerability_and_repair.2.1⟩⟩

theorem target_link2_erdos689_primorial_waste :
    (∀ n : Nat, TwoCoverable n → 2 * n ≤ bareCapacity n) ∧
    (bareCapacity 137 = 274 ∧ ¬ TwoCoverable 137) ∧
    (winSum w3 0 30 = 30 ∧ winSum w4 0 210 = 232 ∧ winSum w5 0 2310 = 2692) ∧
    (bareCapacity 210 = 434 ∧ ¬ TwoCoverable 210) ∧
    (∀ n : Nat, 1 ≤ n → n ≤ 232 → ¬ TwoCoverable n) :=
  ⟨twoCoverable_implies_bareCapacity_ge,
   erdos689_bare_tight_137_killed_by_P3,
   ⟨primorial_waste_exact_constants.1,
    primorial_waste_exact_constants.2.2.1,
    primorial_waste_exact_constants.2.2.2.2.1⟩,
   ⟨erdos689_full_period_210_via_P4.1,
    erdos689_full_period_210_via_P4.2.2⟩,
   erdos689_unconditional_impossibility_1_to_232⟩

theorem target_link3_bambah_chowla_and_record_gaps :
    (∀ n : Nat, n % 4 = 3 → ¬ IsSumTwoSq n) ∧
    (∀ N : Nat, N < bambahChowlaNext N ∧ IsSumTwoSq (bambahChowlaNext N) ∧
      (bambahChowlaNext N - N - 1) ^ 4 ≤ 64 * N) ∧
    (IsExactGap 20 25 ∧ IsExactGap 74 80 ∧ IsExactGap 90 97 ∧
     IsExactGap 185 193 ∧ IsExactGap 377 386 ∧ IsExactGap 986 997 ∧
     IsExactGap 1493 1508) :=
  ⟨no_sum_two_sq_mod4_eq3,
   bambah_chowla_universal_bound,
   ⟨erdos222_record_gaps_certified.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.2.2.2.2.1,
    erdos222_record_gaps_certified.2.2.2.2.2.2.2.2.2⟩⟩

theorem target_link4_bilinear_rank_and_wave6 :
    (∀ (a b : Nat → Int) (e : Nat), e < 4 →
      evalBilinear 4 7 (strassenW e) strassenU strassenV a b =
      evalTargetForm 4 (matMulTarget 2 e) a b) ∧
    (∀ (a b : Nat → Int) (e : Nat), e < 9 →
      evalBilinear 9 23 (ladermanW e) ladermanU ladermanV a b =
      evalTargetForm 9 (matMulTarget 3 e) a b) ∧
    (∀ L U : Nat, L < U → ∃ x y : Nat, (L ≤ x ∧ x ≤ U) ∧ (L ≤ y ∧ y ≤ U) ∧ x ≠ y) ∧
    (∀ x n : Nat, 1 + n * x ≤ (1 + x) ^ n) :=
  ⟨strassen_7_universal_identity,
   laderman_23_universal_identity,
   interval_bound_leaves_value_undetermined,
   bernoulli_nat_ineq⟩

theorem target_link5_live_census_49570 :
    (rowsOpen + rowsPending + rowsKnown + rowsMisstated + rowsStep + rowsWarmup = rowsTotal) ∧
    (ptsOpen + ptsPending + ptsKnown + ptsMisstated + ptsStep + ptsWarmup = ptsTotal) ∧
    ((ptsTotal - ptsOpen) * 1000 > 899 * ptsTotal) ∧
    (top25ZeroOpenPts.length = 7 ∧ top25ZeroOpenPts.foldl (· + ·) 0 = 291358 ∧ 291358 > 2 * ptsOpen) ∧
    (wave6ReviewPts.foldl (· + ·) 0 = 292 ∧ othernesOpenIssues + othernesClosedIssues = othernesTotalIssues ∧
      othernesPRsSubmitted = 0) :=
  ⟨live_census_exact_conservation.1,
   live_census_exact_conservation.2,
   live_census_non_open_exceeds_899_permille.2.1,
   ⟨top25_zero_open_skew_exceeds_twice_all_open.1,
    top25_zero_open_skew_exceeds_twice_all_open.2.1,
    top25_zero_open_skew_exceeds_twice_all_open.2.2.2⟩,
   ⟨aist_downgrade_and_wave6_audit_totals.2.2.2.1,
    aist_downgrade_and_wave6_audit_totals.2.2.2.2.1,
    aist_downgrade_and_wave6_audit_totals.2.2.2.2.2⟩⟩

end AutoImplicitCovering.Solution
