module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum E14 — Live 2026-12-07 Full-Catalog Ledger Conservation & Review-Pipeline Collapse

Exact machine-checked accounting over the complete 2026-12-07T12:29 UTC `https://lefttosolve.com/api/solved`
snapshot (`20,277,964` bytes, `48,938` merged entries, `1,378,986` awarded points, `1,456` unique
contributors), compared directly against the pinned 2026-12-05 baseline (`35,558` entries, `954,140`
points, `8,258` pending).

Every theorem in this module depends on **ZERO** axioms (`[]`).
-/

@[expose] public section

namespace LtsErrata.LiveCensus20261207

/-- Live 2026-12-07T12:29 UTC `lefttosolve.com/api/solved` outcome counts. -/
def countStep : Nat := 19161
def countPending : Nat := 16325
def countKnown : Nat := 8350
def countOpen : Nat := 3093
def countMisstated : Nat := 1927
def countWarmup : Nat := 82
def countTotal : Nat := 48938

/-- Live 2026-12-07T12:29 UTC `lefttosolve.com/api/solved` awarded points by outcome. -/
def ptsStep : Nat := 89327
def ptsPending : Nat := 751739
def ptsKnown : Nat := 303896
def ptsOpen : Nat := 139966
def ptsMisstated : Nat := 93865
def ptsWarmup : Nat := 193
def ptsTotal : Nat := 1378986

/-- Confirmed-open family decomposition (`3,093` total). -/
def openOEIS : Nat := 2728
def openMO : Nat := 286
def openArxiv : Nat := 30
def openMSE : Nat := 18
def openOtherFC : Nat := 11
def openErdos : Nat := 11
def openOPG : Nat := 9
def openWiki : Nat := 0

/-- 2026-12-05 baseline constants for exact 48-hour growth comparison. -/
def dec05Total : Nat := 35558
def dec05Pending : Nat := 8258
def dec05Misstated : Nat := 1918
def dec05PtsTotal : Nat := 954140
def dec05PtsNonOpen : Nat := 831889

/-- Seven Top-25 leaderboard accounts on 2026-12-07 holding `0` confirmed-open solves
(`#1 @faddat`, `#3 @AndrewG179`, `#8 @kent234535`, `#11 @Interne52105110`, `#14 @pankajarm`,
`#19 @bigdegenenergy`, `#23 @cdev9`). -/
def top25ZeroOpenPts : List Nat := [114682, 57678, 36992, 28562, 22242, 15343, 11900]

theorem census_count_conservation :
    countStep + countPending + countKnown + countOpen + countMisstated + countWarmup = countTotal := by
  decide

theorem census_points_conservation :
    ptsStep + ptsPending + ptsKnown + ptsOpen + ptsMisstated + ptsWarmup = ptsTotal := by
  decide

theorem census_open_family_conservation :
    openOEIS + openMO + openArxiv + openMSE + openOtherFC + openErdos + openOPG + openWiki = countOpen := by
  decide

/-- Non-confirmed-open point share strictly exceeds `89.84%` (`1,239,020 / 1,378,986 = 89.85%`),
strictly worse than the 2026-12-05 baseline (`831,889 / 954,140 = 87.19%`). -/
theorem census_non_open_point_share_surge :
    let nonOpenPts := ptsTotal - ptsOpen
    nonOpenPts = 1239020 ∧
    nonOpenPts * 10000 > 8984 * ptsTotal ∧
    nonOpenPts * dec05PtsTotal > dec05PtsNonOpen * ptsTotal := by
  decide

/-- Pending unreviewed backlog surged by `+8,067` (`+97.69%`, strictly `> 97%`) in 48 hours,
while `misstated` detections increased by only `+9` (`1,918 -> 1,927`) and unreviewed `pending`
points alone exceed `54.51%` of all leaderboard points. -/
theorem census_pending_review_collapse :
    countPending - dec05Pending = 8067 ∧
    countPending * 100 > 197 * dec05Pending ∧
    countMisstated - dec05Misstated = 9 ∧
    ptsPending * 10000 > 5451 * ptsTotal := by
  decide

/-- OEIS dominance & zero Wikipedia confirmed solves: `2,728 / 3,093 = 88.20%` of all confirmed-open
solves are OEIS sequences, leaving exactly `365` non-OEIS confirmed-open solves and `0` Wikipedia. -/
theorem census_oeis_dominance_and_zero_wikipedia :
    openOEIS * 10000 > 8819 * countOpen ∧
    countOpen - openOEIS = 365 ∧
    openWiki = 0 := by
  decide

/-- Global `#1` (`@faddat`, `114,682 pts`) and 7 of the Top 25 accounts hold `0` confirmed-open
solves while holding `287,399` combined leaderboard points (`> 20.8%` of all site points!). -/
theorem census_top25_zero_open_concentration :
    top25ZeroOpenPts.length = 7 ∧
    top25ZeroOpenPts.foldl (· + ·) 0 = 287399 ∧
    287399 * 1000 > 208 * ptsTotal := by
  decide

end LtsErrata.LiveCensus20261207
