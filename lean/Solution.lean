module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring

/-!
# Palomar Verified Solution (`Solution.lean`)

Discharges all six headline theorem obligations declared in `Challenge.lean` with
exact types, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms,
and 100% zero `Classical.choice` (`[propext, Quot.sound]` only).
-/

namespace Right2SolveScoring.Palomar

@[expose] public section

open Right2SolveScoring
open Right2SolveScoring.NonVacuity
open Right2SolveScoring.AdversarialTests

theorem p01_subindex_and_ormec_bounds :
    (∀ m : EntityMetrics, m.flaggedBogus ≤ m.reviewedTotal → asoi m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.zeroMathlibPct ≤ 100 → m.choiceFreePct ≤ 100 → fvtai m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.fair4rsPassed ≤ 16 → rsei m ≤ 1000) ∧
    (∀ m : EntityMetrics, rcti m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.validBounds → ∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 →
      ormec1000 m wA wF wR wC ≤ 100000) :=
  ⟨asoi_le_1000, fvtai_le_1000, rsei_le_1000, rcti_le_1000, ormec1000_le_100000⟩

theorem p02_monotonicity_laws :
    (∀ (m : EntityMetrics) (p : Nat), m.frozenPdfs ≤ p → asoi m ≤ asoi { m with frozenPdfs := p }) ∧
    (∀ (m : EntityMetrics) (k : Nat), m.independentKernels ≤ k → fvtai m ≤ fvtai { m with independentKernels := k }) ∧
    (∀ (m : EntityMetrics) (t : Nat), m.provedTheorems ≤ t → fvtai m ≤ fvtai { m with provedTheorems := t }) ∧
    (∀ (m : EntityMetrics) (o : Nat), m.oracleLanguages ≤ o → rsei m ≤ rsei { m with oracleLanguages := o }) ∧
    (∀ (m : EntityMetrics) (r : Nat), m.rawCatalogProofs ≤ r → rcti m ≤ rcti { m with rawCatalogProofs := r }) :=
  ⟨asoi_mono_pdfs, fvtai_mono_kernels, fvtai_mono_theorems, rsei_mono_oracles, rcti_mono_raw⟩

theorem p03_othernes_exact_and_3x_standard_dominance :
    asoi othernesMetrics = 1000 ∧
    fvtai othernesMetrics = 939 ∧
    rsei othernesMetrics = 984 ∧
    rcti othernesMetrics = 37 ∧
    ormec1000 othernesMetrics 30 30 25 15 = 83325 ∧
    (∀ e ∈ ltsBenchmarks, ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15) ∧
    (∀ e ∈ ltsBenchmarks, 3 * ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15) :=
  ⟨othernes_scores_exact.1, othernes_scores_exact.2.1, othernes_scores_exact.2.2.1,
   othernes_scores_exact.2.2.2.1, othernes_scores_exact.2.2.2.2,
   othernes_beats_all_standard, othernes_gt_3x_all_standard⟩

theorem p04_othernes_dominates_simplex_le50 :
    ∀ wA wF wR wC : Nat,
      wA + wF + wR + wC = 100 →
      wC ≤ 50 →
      ∀ e ∈ ltsBenchmarks,
        ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC :=
  othernes_dominates_simplex_le50

theorem p05_lts_ledger_conservation_and_noise_bounds :
    (ltsCountPending + ltsCountKnown + ltsCountOpen + ltsCountMisstated + ltsCountStep + ltsCountWarmup = ltsTotalProofs) ∧
    (ltsPtsPending + ltsPtsKnown + ltsPtsOpen + ltsPtsMisstated + ltsPtsStep + ltsPtsWarmup = ltsTotalPoints) ∧
    ((ltsTotalPoints - ltsPtsOpen) * 1000 > 871 * ltsTotalPoints) ∧
    (ltsOpenReviewConfirmed + ltsOpenReviewKnown + ltsOpenReviewFlagged = ltsOpenReviewTotal) ∧
    (ltsOpenReviewFlagged * 1000 > 230 * ltsOpenReviewTotal) ∧
    ((ltsArxivKnown + ltsArxivFlagged) * 1000 > 944 * ltsArxivTotal) ∧
    (ltsWpConfirmed = 0 ∧ ltsWpKnown + ltsWpFlagged = ltsWpTotal) :=
  ⟨lts_total_proofs_eq, lts_total_points_eq, lts_non_confirmed_points_gt_871_per_mille,
   lts_open_review_total_eq, lts_flagged_gt_230_per_mille, lts_arxiv_non_novel_gt_944_per_mille,
   lts_wikipedia_zero_confirmed⟩

theorem p06_nonvacuity_and_honest_crossover_boundaries :
    (∀ e ∈ allBenchmarkEntities, e.validBounds) ∧
    ltsBenchmarks.length = 14 ∧
    (ormec1000 othernesMetrics 0 0 0 100 < ormec1000 jleguinaMetrics 0 0 0 100) ∧
    (ormec1000 othernesMetrics 0 0 0 100 < ormec1000 marcusbuffettMetrics 0 0 0 100) ∧
    ¬ (∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 → wC ≤ 51 →
        ∀ e ∈ ltsBenchmarks, ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) ∧
    ¬ (∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 → wC ≤ 100 →
        ∀ e ∈ ltsBenchmarks, ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) :=
  ⟨nonvac_all_entities_valid, nonvac_lts_benchmarks_nonempty.1,
   jleguina_beats_othernes_at_pure_rcti, marcusbuffett_beats_othernes_at_pure_rcti,
   not_simplex_dominance_at_wC_51, not_simplex_dominance_at_wC_100⟩

end

end Right2SolveScoring.Palomar
