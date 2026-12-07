module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import AutoImplicitCovering
public import Solution

/-!
# Palomar Verified Solution (`PalomarSolution.lean`)

Zero-`sorry`, zero-Mathlib, zero-`Classical.choice` proofs matching `PalomarChallenge.lean`
verbatim and exported through all six independent Lean 4.35.0 kernels.
-/

@[expose] public section

namespace Palomar

open AutoImplicitCovering.GhostFilterSoundness
open AutoImplicitCovering.Erdos689PrimeCovering
open AutoImplicitCovering.BambahChowlaAndTwoSquares
open AutoImplicitCovering.Wave6KnownAndAlgebra
open AutoImplicitCovering.LiveCensus49570

theorem main_link1_ghost_filter_soundness :
    (∀ P : Nat → Prop, ¬ (∀ F : SimpleFilter Nat, Frequently P F)) ∧
    (∀ P : Nat → Prop, (∀ F : ProperFilter Nat, Frequently P F.toSimpleFilter) ↔ (∀ n : Nat, P n)) ∧
    (∀ k : Nat, 1 ≤ k →
      Frequently (fun n => k ≤ n) atTopFilter.toSimpleFilter ∧
      ¬ (∀ F : ProperFilter Nat, Frequently (fun n => k ≤ n) F.toSimpleFilter)) ∧
    (admitsGhostBinder ltsCheckShConfig true = true ∧
      isGhostBinderSafe repairedCheckShConfig) :=
  AutoImplicitCovering.Solution.target_link1_ghost_filter_soundness

theorem main_link2_erdos689_primorial_waste :
    (∀ n : Nat, TwoCoverable n → 2 * n ≤ bareCapacity n) ∧
    (bareCapacity 137 = 274 ∧ ¬ TwoCoverable 137) ∧
    (winSum w3 0 30 = 30 ∧ winSum w4 0 210 = 232 ∧ winSum w5 0 2310 = 2692) ∧
    (bareCapacity 210 = 434 ∧ ¬ TwoCoverable 210) ∧
    (∀ n : Nat, 1 ≤ n → n ≤ 232 → ¬ TwoCoverable n) :=
  AutoImplicitCovering.Solution.target_link2_erdos689_primorial_waste

theorem main_link3_bambah_chowla_and_record_gaps :
    (∀ n : Nat, n % 4 = 3 → ¬ IsSumTwoSq n) ∧
    (∀ N : Nat, N < bambahChowlaNext N ∧ IsSumTwoSq (bambahChowlaNext N) ∧
      (bambahChowlaNext N - N - 1) ^ 4 ≤ 64 * N) ∧
    (IsExactGap 20 25 ∧ IsExactGap 74 80 ∧ IsExactGap 90 97 ∧
     IsExactGap 185 193 ∧ IsExactGap 377 386 ∧ IsExactGap 986 997 ∧
     IsExactGap 1493 1508) :=
  AutoImplicitCovering.Solution.target_link3_bambah_chowla_and_record_gaps

theorem main_link4_bilinear_rank_and_wave6 :
    (∀ (a b : Nat → Int) (e : Nat), e < 4 →
      evalBilinear 4 7 (strassenW e) strassenU strassenV a b =
      evalTargetForm 4 (matMulTarget 2 e) a b) ∧
    (∀ (a b : Nat → Int) (e : Nat), e < 9 →
      evalBilinear 9 23 (ladermanW e) ladermanU ladermanV a b =
      evalTargetForm 9 (matMulTarget 3 e) a b) ∧
    (∀ L U : Nat, L < U → ∃ x y : Nat, (L ≤ x ∧ x ≤ U) ∧ (L ≤ y ∧ y ≤ U) ∧ x ≠ y) ∧
    (∀ x n : Nat, 1 + n * x ≤ (1 + x) ^ n) :=
  AutoImplicitCovering.Solution.target_link4_bilinear_rank_and_wave6

theorem main_link5_live_census_49570 :
    (rowsOpen + rowsPending + rowsKnown + rowsMisstated + rowsStep + rowsWarmup = rowsTotal) ∧
    (ptsOpen + ptsPending + ptsKnown + ptsMisstated + ptsStep + ptsWarmup = ptsTotal) ∧
    ((ptsTotal - ptsOpen) * 1000 > 899 * ptsTotal) ∧
    (top25ZeroOpenPts.length = 7 ∧ top25ZeroOpenPts.foldl (· + ·) 0 = 291358 ∧ 291358 > 2 * ptsOpen) ∧
    (wave6ReviewPts.foldl (· + ·) 0 = 292 ∧ othernesOpenIssues + othernesClosedIssues = othernesTotalIssues ∧
      othernesPRsSubmitted = 0) :=
  AutoImplicitCovering.Solution.target_link5_live_census_49570

end Palomar
