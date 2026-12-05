module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Right2Solve Entity-Blind Scoring Definitions (`Right2SolveScoring.Definitions`)

Pure zero-Mathlib definitions matching `data/scorecard.json` and `scripts/verify_scoring_oracle.py`
field-for-field. Contains zero proofs and zero `sorry` declarations so `Challenge.lean` can
import this module as a clean standalone specification.
-/

namespace Right2SolveScoring

@[expose] public section

/-- Canonical 28-field entity record matching `data/scorecard.json` verbatim. -/
structure EntityMetrics where
  id : String
  name : String
  role : String
  frozenPdfs : Nat
  dois : Nat
  swhids : Nat
  hasOrcid : Bool
  confirmedResearch : Nat
  reviewedTotal : Nat
  flaggedBogus : Nat
  independentKernels : Nat
  zeroMathlibPct : Nat
  choiceFreePct : Nat
  provedTheorems : Nat
  hasPalomarTamper : Bool
  hasNonvacuityAdversarial : Bool
  zeroNativeCustomAx : Bool
  autoImplicitFalse : Bool
  oracleLanguages : Nat
  hasSlsa : Bool
  hasRfc3161 : Bool
  hasOts : Bool
  fair4rsPassed : Nat
  hasClaimsLedger : Bool
  hasPreregLimits : Bool
  rawCatalogProofs : Nat
  confirmedOeisForum : Nat
  nineDayPrs : Nat
  deriving Repr, DecidableEq

/-- Constructive validity bounds matching `_validate_entity_metrics` in `scripts/verify_scoring_oracle.py`. -/
def EntityMetrics.validBounds (m : EntityMetrics) : Prop :=
  m.flaggedBogus ≤ m.reviewedTotal ∧
  m.zeroMathlibPct ≤ 100 ∧
  m.choiceFreePct ≤ 100 ∧
  m.fair4rsPassed ≤ 16

/-- Signal-to-noise fidelity sub-component of `ASOI` in tenths (`0..200`). -/
def fidelityPts (m : EntityMetrics) : Nat :=
  if m.reviewedTotal = 0 then 0
  else ((m.reviewedTotal - m.flaggedBogus) * 200) / m.reviewedTotal

/-- Academic Scholarly Output Index (`ASOI`) in tenths (`0..1000`). -/
def asoi (m : EntityMetrics) : Nat :=
  min 250 (m.frozenPdfs * 25) +
  min 100 (m.dois * 10) +
  min 100 (m.swhids * 10) +
  (if m.hasOrcid then 50 else 0) +
  min 300 (m.confirmedResearch * 35) +
  fidelityPts m

/-- Formal Verification & TCB Assurance Index (`FVTAI`) in tenths (`0..1000`). -/
def fvtai (m : EntityMetrics) : Nat :=
  min 250 (m.independentKernels * 42) +
  (m.zeroMathlibPct * 150) / 100 +
  (m.choiceFreePct * 100) / 100 +
  min 200 ((Nat.log2 (m.provedTheorems + 1) * 200) / 18) +
  (if m.hasPalomarTamper then 100 else 0) +
  (if m.hasNonvacuityAdversarial then 100 else 0) +
  (if m.zeroNativeCustomAx then 50 else 0) +
  (if m.autoImplicitFalse then 50 else 0)

/-- Research Software Engineering & Provenance Index (`RSEI`) in tenths (`0..1000`). -/
def rsei (m : EntityMetrics) : Nat :=
  min 250 (m.oracleLanguages * 32) +
  (if m.hasSlsa then 100 else 0) +
  (if m.hasRfc3161 then 75 else 0) +
  (if m.hasOts then 75 else 0) +
  (m.fair4rsPassed * 250) / 16 +
  (if m.hasClaimsLedger then 125 else 0) +
  (if m.hasPreregLimits then 125 else 0)

/-- Raw External Catalog Throughput Index (`RCTI`) in tenths (`0..1000`). -/
def rcti (m : EntityMetrics) : Nat :=
  min 400 ((m.rawCatalogProofs * 400) / 2027) +
  min 350 ((m.confirmedOeisForum * 350) / 586) +
  min 250 ((m.nineDayPrs * 250) / 2027)

/-- Weighted composite ORMEC score in thousandths (`0..100000`) for weights summing to `100`. -/
def ormec1000 (m : EntityMetrics) (wA wF wR wC : Nat) : Nat :=
  wA * asoi m + wF * fvtai m + wR * rsei m + wC * rcti m

/-- Standard baseline weight vector `(wA, wF, wR, wC) = (30, 30, 25, 15)`. -/
def stdWA : Nat := 30
def stdWF : Nat := 30
def stdWR : Nat := 25
def stdWC : Nat := 15

/-- Exact raw entity metrics for `othernes` from `data/scorecard.json`. -/
def othernesMetrics : EntityMetrics where
  id := "othernes"
  name := "0thernes (Alexander S. Donahue)"
  role := "Solo Sovereign Multi-Kernel Lab (Unified Dec 5)"
  frozenPdfs := 66
  dois := 34
  swhids := 57
  hasOrcid := true
  confirmedResearch := 9
  reviewedTotal := 120
  flaggedBogus := 0
  independentKernels := 6
  zeroMathlibPct := 94
  choiceFreePct := 60
  provedTheorems := 227377
  hasPalomarTamper := true
  hasNonvacuityAdversarial := true
  zeroNativeCustomAx := true
  autoImplicitFalse := true
  oracleLanguages := 8
  hasSlsa := true
  hasRfc3161 := true
  hasOts := true
  fair4rsPassed := 15
  hasClaimsLedger := true
  hasPreregLimits := true
  rawCatalogProofs := 120
  confirmedOeisForum := 0
  nineDayPrs := 120

/-- Exact raw entity metrics for `marcusbuffett` from `data/scorecard.json`. -/
def marcusbuffettMetrics : EntityMetrics where
  id := "marcusbuffett"
  name := "marcusbuffett"
  role := "LTS #1 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 3
  reviewedTotal := 685
  flaggedBogus := 227
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 18123
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 2027
  confirmedOeisForum := 112
  nineDayPrs := 2027

/-- Exact raw entity metrics for `jleguina` from `data/scorecard.json`. -/
def jleguinaMetrics : EntityMetrics where
  id := "jleguina"
  name := "jleguina"
  role := "LTS #3 Pts / #1 Wiki Lemmas"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 774
  flaggedBogus := 4
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 29573
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 1154
  confirmedOeisForum := 586
  nineDayPrs := 1154

/-- Exact raw entity metrics for `Genbox` from `data/scorecard.json`. -/
def genboxMetrics : EntityMetrics where
  id := "Genbox"
  name := "Genbox"
  role := "LTS #2 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 1
  reviewedTotal := 633
  flaggedBogus := 327
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 13277
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 1461
  confirmedOeisForum := 113
  nineDayPrs := 1461

/-- Exact raw entity metrics for `ivillar` from `data/scorecard.json`. -/
def ivillarMetrics : EntityMetrics where
  id := "ivillar"
  name := "ivillar"
  role := "LTS #5 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 522
  flaggedBogus := 47
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 9253
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 1144
  confirmedOeisForum := 171
  nineDayPrs := 1144

/-- Exact raw entity metrics for `xor2k` from `data/scorecard.json`. -/
def xor2kMetrics : EntityMetrics where
  id := "xor2k"
  name := "xor2k"
  role := "LTS #4 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 1
  reviewedTotal := 324
  flaggedBogus := 77
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 14825
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 1069
  confirmedOeisForum := 27
  nineDayPrs := 1069

/-- Exact raw entity metrics for `Volkopat` from `data/scorecard.json`. -/
def volkopatMetrics : EntityMetrics where
  id := "Volkopat"
  name := "Volkopat"
  role := "LTS #7 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 1
  reviewedTotal := 400
  flaggedBogus := 8
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 9538
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 598
  confirmedOeisForum := 102
  nineDayPrs := 598

/-- Exact raw entity metrics for `dogaozden` from `data/scorecard.json`. -/
def dogaozdenMetrics : EntityMetrics where
  id := "dogaozden"
  name := "dogaozden"
  role := "LTS #13 Pts / Step-Farming Outlier"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 64
  flaggedBogus := 25
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 5646
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 1243
  confirmedOeisForum := 1
  nineDayPrs := 1243

/-- Exact raw entity metrics for `Mapika` from `data/scorecard.json`. -/
def mapikaMetrics : EntityMetrics where
  id := "Mapika"
  name := "Mapika"
  role := "LTS #3 Research-Paper Solves"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 3
  reviewedTotal := 33
  flaggedBogus := 3
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 1986
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 120
  confirmedOeisForum := 8
  nineDayPrs := 120

/-- Exact raw entity metrics for `coracle-us` from `data/scorecard.json`. -/
def coracleUsMetrics : EntityMetrics where
  id := "coracle-us"
  name := "coracle-us"
  role := "LTS #2 Research-Paper Solves"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 4
  reviewedTotal := 24
  flaggedBogus := 0
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 332
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 27
  confirmedOeisForum := 11
  nineDayPrs := 27

/-- Exact raw entity metrics for `tatashbar` from `data/scorecard.json`. -/
def tatashbarMetrics : EntityMetrics where
  id := "tatashbar"
  name := "tatashbar"
  role := "LTS #1 Research-Paper Solves"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 4
  reviewedTotal := 8
  flaggedBogus := 0
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 346
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 16
  confirmedOeisForum := 2
  nineDayPrs := 16

/-- Exact raw entity metrics for `connoranderson` from `data/scorecard.json`. -/
def connorandersonMetrics : EntityMetrics where
  id := "connoranderson"
  name := "connoranderson"
  role := "LTS #1 Non-OEIS (MO/MSE)"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 162
  flaggedBogus := 28
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 3047
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 201
  confirmedOeisForum := 60
  nineDayPrs := 201

/-- Exact raw entity metrics for `Solfanbtc` from `data/scorecard.json`. -/
def solfanbtcMetrics : EntityMetrics where
  id := "Solfanbtc"
  name := "Solfanbtc"
  role := "LTS #3 Non-OEIS (MO/MSE)"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 140
  flaggedBogus := 22
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 2538
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 211
  confirmedOeisForum := 50
  nineDayPrs := 211

/-- Exact raw entity metrics for `max-otc` from `data/scorecard.json`. -/
def maxOtcMetrics : EntityMetrics where
  id := "max-otc"
  name := "max-otc"
  role := "LTS #10 Official Points"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 196
  flaggedBogus := 140
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 1033
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 432
  confirmedOeisForum := 3
  nineDayPrs := 432

/-- Exact raw entity metrics for `AndrewG179` from `data/scorecard.json`. -/
def andrewG179Metrics : EntityMetrics where
  id := "AndrewG179"
  name := "AndrewG179"
  role := "LTS #9 Official Points (0 Confirmed)"
  frozenPdfs := 0
  dois := 0
  swhids := 0
  hasOrcid := false
  confirmedResearch := 0
  reviewedTotal := 1
  flaggedBogus := 1
  independentKernels := 1
  zeroMathlibPct := 0
  choiceFreePct := 0
  provedTheorems := 600
  hasPalomarTamper := false
  hasNonvacuityAdversarial := false
  zeroNativeCustomAx := true
  autoImplicitFalse := false
  oracleLanguages := 0
  hasSlsa := false
  hasRfc3161 := false
  hasOts := false
  fair4rsPassed := 4
  hasClaimsLedger := false
  hasPreregLimits := false
  rawCatalogProofs := 456
  confirmedOeisForum := 0
  nineDayPrs := 456

/-- All 14 benchmark `lefttosolve.com` leaders from `data/scorecard.json`. -/
def ltsBenchmarks : List EntityMetrics := [
  marcusbuffettMetrics,
  jleguinaMetrics,
  genboxMetrics,
  ivillarMetrics,
  xor2kMetrics,
  volkopatMetrics,
  dogaozdenMetrics,
  mapikaMetrics,
  coracleUsMetrics,
  tatashbarMetrics,
  connorandersonMetrics,
  solfanbtcMetrics,
  maxOtcMetrics,
  andrewG179Metrics
]

/-- Complete 15-entity evaluation cohort (`othernes` plus all 14 LTS benchmark leaders). -/
def allBenchmarkEntities : List EntityMetrics :=
  othernesMetrics :: ltsBenchmarks

/-- Pinned Dec 5 `lefttosolve.com` ledger constants matching `data/scorecard.json`. -/
def ltsTotalProofs : Nat := 35558
def ltsTotalPoints : Nat := 954140
def ltsUniqueSolvers : Nat := 1237
def ltsContributorsJoined : Nat := 5705
def ltsHandedBackTotal : Nat := 380884

def ltsCountPending : Nat := 8258
def ltsCountKnown : Nat := 7862
def ltsCountOpen : Nat := 2693
def ltsCountMisstated : Nat := 1918
def ltsCountStep : Nat := 14745
def ltsCountWarmup : Nat := 82

def ltsPtsPending : Nat := 371102
def ltsPtsKnown : Nat := 284812
def ltsPtsOpen : Nat := 122251
def ltsPtsMisstated : Nat := 93682
def ltsPtsStep : Nat := 82100
def ltsPtsWarmup : Nat := 193

def ltsOpenReviewConfirmed : Nat := 2699
def ltsOpenReviewKnown : Nat := 4508
def ltsOpenReviewFlagged : Nat := 2159
def ltsOpenReviewTotal : Nat := 9366

def ltsArxivTotal : Nat := 507
def ltsArxivConfirmed : Nat := 28
def ltsArxivKnown : Nat := 338
def ltsArxivFlagged : Nat := 141

def ltsWpTotal : Nat := 56
def ltsWpConfirmed : Nat := 0
def ltsWpKnown : Nat := 20
def ltsWpFlagged : Nat := 36

def ltsCommFlagged : Nat := 243
def ltsCommKnown : Nat := 557
def ltsCommChecked : Nat := 38
def ltsCommTotal : Nat := 838

def ltsPolarityAllDisproof : Nat := 3206
def ltsPolarityAllProof : Nat := 32352
def ltsPolarityNonOeisProof : Nat := 202
def ltsPolarityNonOeisDisproof : Nat := 128

def ltsDailyVelocityCounts : List Nat := [529, 3249, 10481, 10460, 4028, 1779, 1613, 894, 2525]

end

end Right2SolveScoring
