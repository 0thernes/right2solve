module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring.Definitions

/-!
# LTS Ledger Conservation & Signal-to-Noise Theorems (`Right2SolveScoring.LedgerConservation`)

Zero-Mathlib, zero-`Classical.choice` (`[]`) kernel proofs of exact conservation and
proportion bounds on the `lefttosolve.com` `35,558`-PR / `954,140`-point Dec 5 ledger.
-/

namespace Right2SolveScoring

@[expose] public section

/-- Exact PR count conservation across all 6 LTS outcome categories (`35,558`). -/
theorem lts_total_proofs_eq :
    ltsCountPending + ltsCountKnown + ltsCountOpen +
    ltsCountMisstated + ltsCountStep + ltsCountWarmup = ltsTotalProofs :=
  rfl

/-- Exact point-pool conservation across all 6 LTS outcome categories (`954,140`). -/
theorem lts_total_points_eq :
    ltsPtsPending + ltsPtsKnown + ltsPtsOpen +
    ltsPtsMisstated + ltsPtsStep + ltsPtsWarmup = ltsTotalPoints :=
  rfl

/-- Strict lower bound: non-confirmed-open points exceed `871 / 1000` (`87.1%`) of `954,140` (`831,889 / 954,140 ≈ 87.187%`). -/
theorem lts_non_confirmed_points_gt_871_per_mille :
    (ltsTotalPoints - ltsPtsOpen) * 1000 > 871 * ltsTotalPoints := by
  decide

/-- Exact open-review prefix partition conservation (`2,699 + 4,508 + 2,159 = 9,366`). -/
theorem lts_open_review_total_eq :
    ltsOpenReviewConfirmed + ltsOpenReviewKnown + ltsOpenReviewFlagged = ltsOpenReviewTotal :=
  rfl

/-- Strict lower bound: flagged bogus statements exceed `230 / 1000` (`23.0%`) of `9,366` (`2,159 / 9,366 ≈ 23.051%`). -/
theorem lts_flagged_gt_230_per_mille :
    ltsOpenReviewFlagged * 1000 > 230 * ltsOpenReviewTotal := by
  decide

/-- Strict lower bound: non-novel/flagged `arxiv-*` submissions exceed `944 / 1000` (`94.4%`) of `507` (`479 / 507 ≈ 94.477%`). -/
theorem lts_arxiv_non_novel_gt_944_per_mille :
    (ltsArxivKnown + ltsArxivFlagged) * 1000 > 944 * ltsArxivTotal := by
  decide

/-- Exact Wikipedia (`wp-*`) failure identity: `0` confirmed novel solves and `20 + 36 = 56`. -/
theorem lts_wikipedia_zero_confirmed :
    ltsWpConfirmed = 0 ∧ ltsWpKnown + ltsWpFlagged = ltsWpTotal :=
  ⟨rfl, rfl⟩

/-- Exact 9-day daily velocity sum conservation (`35,558` PRs across Nov 26 – Dec 4). -/
theorem lts_daily_velocity_conservation :
    ltsDailyVelocityCounts.sum = ltsTotalProofs :=
  rfl

/-- Exact proof/disproof polarity and community-review conservation identities. -/
theorem lts_polarity_and_community_conservation :
    ltsPolarityAllDisproof + ltsPolarityAllProof = ltsTotalProofs ∧
    ltsCommFlagged + ltsCommKnown + ltsCommChecked = ltsCommTotal :=
  ⟨rfl, rfl⟩

end

end Right2SolveScoring
