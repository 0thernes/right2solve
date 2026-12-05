module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring.Definitions

/-!
# Palomar Challenge Specification (`Challenge.lean`)

Excluded from `defaultTargets` in `lakefile.toml`; imports ONLY
`Right2SolveScoring.Definitions` (zero proofs, zero `sorry`) and declares the six
headline theorem obligations discharged by `Solution.lean` for independent
comparator verification (`comparator.json`, permitted axioms `["propext", "Quot.sound"]`).
-/

namespace Right2SolveScoring.Palomar

@[expose] public section

open Right2SolveScoring

theorem p01_subindex_and_ormec_bounds :
    (∀ m : EntityMetrics, m.flaggedBogus ≤ m.reviewedTotal → asoi m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.zeroMathlibPct ≤ 100 → m.choiceFreePct ≤ 100 → fvtai m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.fair4rsPassed ≤ 16 → rsei m ≤ 1000) ∧
    (∀ m : EntityMetrics, rcti m ≤ 1000) ∧
    (∀ m : EntityMetrics, m.validBounds → ∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 →
      ormec1000 m wA wF wR wC ≤ 100000) := by
  sorry

theorem p02_monotonicity_laws :
    (∀ (m : EntityMetrics) (p : Nat), m.frozenPdfs ≤ p → asoi m ≤ asoi { m with frozenPdfs := p }) ∧
    (∀ (m : EntityMetrics) (k : Nat), m.independentKernels ≤ k → fvtai m ≤ fvtai { m with independentKernels := k }) ∧
    (∀ (m : EntityMetrics) (t : Nat), m.provedTheorems ≤ t → fvtai m ≤ fvtai { m with provedTheorems := t }) ∧
    (∀ (m : EntityMetrics) (o : Nat), m.oracleLanguages ≤ o → rsei m ≤ rsei { m with oracleLanguages := o }) ∧
    (∀ (m : EntityMetrics) (r : Nat), m.rawCatalogProofs ≤ r → rcti m ≤ rcti { m with rawCatalogProofs := r }) := by
  sorry

theorem p03_othernes_exact_and_3x_standard_dominance :
    asoi othernesMetrics = 1000 ∧
    fvtai othernesMetrics = 939 ∧
    rsei othernesMetrics = 984 ∧
    rcti othernesMetrics = 37 ∧
    ormec1000 othernesMetrics 30 30 25 15 = 83325 ∧
    (∀ e ∈ ltsBenchmarks, ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15) ∧
    (∀ e ∈ ltsBenchmarks, 3 * ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15) := by
  sorry

theorem p04_othernes_dominates_simplex_le50 :
    ∀ wA wF wR wC : Nat,
      wA + wF + wR + wC = 100 →
      wC ≤ 50 →
      ∀ e ∈ ltsBenchmarks,
        ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC := by
  sorry

theorem p05_lts_ledger_conservation_and_noise_bounds :
    (ltsCountPending + ltsCountKnown + ltsCountOpen + ltsCountMisstated + ltsCountStep + ltsCountWarmup = ltsTotalProofs) ∧
    (ltsPtsPending + ltsPtsKnown + ltsPtsOpen + ltsPtsMisstated + ltsPtsStep + ltsPtsWarmup = ltsTotalPoints) ∧
    ((ltsTotalPoints - ltsPtsOpen) * 1000 > 871 * ltsTotalPoints) ∧
    (ltsOpenReviewConfirmed + ltsOpenReviewKnown + ltsOpenReviewFlagged = ltsOpenReviewTotal) ∧
    (ltsOpenReviewFlagged * 1000 > 230 * ltsOpenReviewTotal) ∧
    ((ltsArxivKnown + ltsArxivFlagged) * 1000 > 944 * ltsArxivTotal) ∧
    (ltsWpConfirmed = 0 ∧ ltsWpKnown + ltsWpFlagged = ltsWpTotal) := by
  sorry

theorem p06_nonvacuity_and_honest_crossover_boundaries :
    (∀ e ∈ allBenchmarkEntities, e.validBounds) ∧
    ltsBenchmarks.length = 14 ∧
    (ormec1000 othernesMetrics 0 0 0 100 < ormec1000 jleguinaMetrics 0 0 0 100) ∧
    (ormec1000 othernesMetrics 0 0 0 100 < ormec1000 marcusbuffettMetrics 0 0 0 100) ∧
    ¬ (∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 → wC ≤ 51 →
        ∀ e ∈ ltsBenchmarks, ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) ∧
    ¬ (∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 → wC ≤ 100 →
        ∀ e ∈ ltsBenchmarks, ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) := by
  sorry

end

end Right2SolveScoring.Palomar
