module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring.Definitions

/-!
# Universal Bounds, Monotonicity & Simplex Dominance (`Right2SolveScoring.Dominance`)

Proves with zero Mathlib and zero `Classical.choice` (`[propext, Quot.sound]`):
1. Universal `[0..1000]` sub-index upper bounds (`asoi_le_1000`, `fvtai_le_1000`,
   `rsei_le_1000`, `rcti_le_1000`) and `[0..100000]` composite bound (`ormec1000_le_100000`).
2. Componentwise monotonicity across all four pillars (including `Nat.log2` scale monotonicity).
3. Exact score equalities for `othernesMetrics` and all 14 `ltsBenchmarks` leaders matching
   `data/scorecard.json` bit-for-bit.
4. Strict `> 3x` dominance at baseline `(30, 30, 25, 15)` (`othernes_beats_all_standard`,
   `othernes_gt_3x_all_standard`).
5. Universal simplex dominance (`othernes_dominates_simplex_le50`) over ALL natural-number
   weight vectors `(wA, wF, wR, wC)` with `wA + wF + wR + wC = 100` and `wC ≤ 50`.
-/

namespace Right2SolveScoring

@[expose] public section

/-- Helper: `fidelityPts` is universally bounded by `200` (`20.0` pts). -/
theorem fidelityPts_le_200 (m : EntityMetrics) (h : m.flaggedBogus ≤ m.reviewedTotal) :
    fidelityPts m ≤ 200 := by
  unfold fidelityPts
  by_cases hz : m.reviewedTotal = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < m.reviewedTotal := Nat.pos_of_ne_zero hz
    have hsub : m.reviewedTotal - m.flaggedBogus ≤ m.reviewedTotal := by omega
    have hmul : (m.reviewedTotal - m.flaggedBogus) * 200 ≤ m.reviewedTotal * 200 :=
      Nat.mul_le_mul_right 200 hsub
    have hdiv := Nat.div_le_div_right (c := m.reviewedTotal) hmul
    have hid : m.reviewedTotal * 200 / m.reviewedTotal = 200 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_left 200 hpos
    rw [hid] at hdiv
    exact hdiv

/-- Universal `ASOI ≤ 1000` (`100.0` pts) whenever `flaggedBogus ≤ reviewedTotal`. -/
theorem asoi_le_1000 (m : EntityMetrics) (h : m.flaggedBogus ≤ m.reviewedTotal) :
    asoi m ≤ 1000 := by
  unfold asoi
  have h1 : min 250 (m.frozenPdfs * 25) ≤ 250 := Nat.min_le_left _ _
  have h2 : min 100 (m.dois * 10) ≤ 100 := Nat.min_le_left _ _
  have h3 : min 100 (m.swhids * 10) ≤ 100 := Nat.min_le_left _ _
  have h4 : (if m.hasOrcid then 50 else 0) ≤ 50 := by cases m.hasOrcid <;> simp
  have h5 : min 300 (m.confirmedResearch * 35) ≤ 300 := Nat.min_le_left _ _
  have h6 : fidelityPts m ≤ 200 := fidelityPts_le_200 m h
  omega

/-- Universal `FVTAI ≤ 1000` (`100.0` pts) whenever percentages are `≤ 100`. -/
theorem fvtai_le_1000 (m : EntityMetrics)
    (hzm : m.zeroMathlibPct ≤ 100) (hcf : m.choiceFreePct ≤ 100) :
    fvtai m ≤ 1000 := by
  unfold fvtai
  have h1 : min 250 (m.independentKernels * 42) ≤ 250 := Nat.min_le_left _ _
  have h2 : (m.zeroMathlibPct * 150) / 100 ≤ 150 := by
    have hmul : m.zeroMathlibPct * 150 ≤ 100 * 150 := Nat.mul_le_mul_right 150 hzm
    exact Nat.le_trans (Nat.div_le_div_right hmul) (by decide)
  have h3 : (m.choiceFreePct * 100) / 100 ≤ 100 := by
    have hmul : m.choiceFreePct * 100 ≤ 100 * 100 := Nat.mul_le_mul_right 100 hcf
    exact Nat.le_trans (Nat.div_le_div_right hmul) (by decide)
  have h4 : min 200 ((Nat.log2 (m.provedTheorems + 1) * 200) / 18) ≤ 200 := Nat.min_le_left _ _
  have h5 : (if m.hasPalomarTamper then 100 else 0) ≤ 100 := by cases m.hasPalomarTamper <;> simp
  have h6 : (if m.hasNonvacuityAdversarial then 100 else 0) ≤ 100 := by
    cases m.hasNonvacuityAdversarial <;> simp
  have h7 : (if m.zeroNativeCustomAx then 50 else 0) ≤ 50 := by cases m.zeroNativeCustomAx <;> simp
  have h8 : (if m.autoImplicitFalse then 50 else 0) ≤ 50 := by cases m.autoImplicitFalse <;> simp
  omega

/-- Universal `RSEI ≤ 1000` (`100.0` pts) whenever `fair4rsPassed ≤ 16`. -/
theorem rsei_le_1000 (m : EntityMetrics) (hf : m.fair4rsPassed ≤ 16) :
    rsei m ≤ 1000 := by
  unfold rsei
  have h1 : min 250 (m.oracleLanguages * 32) ≤ 250 := Nat.min_le_left _ _
  have h2 : (if m.hasSlsa then 100 else 0) ≤ 100 := by cases m.hasSlsa <;> simp
  have h3 : (if m.hasRfc3161 then 75 else 0) ≤ 75 := by cases m.hasRfc3161 <;> simp
  have h4 : (if m.hasOts then 75 else 0) ≤ 75 := by cases m.hasOts <;> simp
  have h5 : (m.fair4rsPassed * 250) / 16 ≤ 250 := by
    have hmul : m.fair4rsPassed * 250 ≤ 16 * 250 := Nat.mul_le_mul_right 250 hf
    exact Nat.le_trans (Nat.div_le_div_right hmul) (by decide)
  have h6 : (if m.hasClaimsLedger then 125 else 0) ≤ 125 := by cases m.hasClaimsLedger <;> simp
  have h7 : (if m.hasPreregLimits then 125 else 0) ≤ 125 := by cases m.hasPreregLimits <;> simp
  omega

/-- Universal `RCTI ≤ 1000` (`100.0` pts) unconditionally for all `EntityMetrics`. -/
theorem rcti_le_1000 (m : EntityMetrics) :
    rcti m ≤ 1000 := by
  unfold rcti
  have h1 : min 400 ((m.rawCatalogProofs * 400) / 2027) ≤ 400 := Nat.min_le_left _ _
  have h2 : min 350 ((m.confirmedOeisForum * 350) / 586) ≤ 350 := Nat.min_le_left _ _
  have h3 : min 250 ((m.nineDayPrs * 250) / 2027) ≤ 250 := Nat.min_le_left _ _
  omega

/-- Universal `ormec1000 ≤ 100000` (`100.000` pts) for valid entities and weights summing to `100`. -/
theorem ormec1000_le_100000 (m : EntityMetrics) (hm : m.validBounds)
    (wA wF wR wC : Nat) (hw : wA + wF + wR + wC = 100) :
    ormec1000 m wA wF wR wC ≤ 100000 := by
  unfold ormec1000
  have ha : asoi m ≤ 1000 := asoi_le_1000 m hm.1
  have hf : fvtai m ≤ 1000 := fvtai_le_1000 m hm.2.1 hm.2.2.1
  have hr : rsei m ≤ 1000 := rsei_le_1000 m hm.2.2.2
  have hc : rcti m ≤ 1000 := rcti_le_1000 m
  have ha' : wA * asoi m ≤ wA * 1000 := Nat.mul_le_mul_left wA ha
  have hf' : wF * fvtai m ≤ wF * 1000 := Nat.mul_le_mul_left wF hf
  have hr' : wR * rsei m ≤ wR * 1000 := Nat.mul_le_mul_left wR hr
  have hc' : wC * rcti m ≤ wC * 1000 := Nat.mul_le_mul_left wC hc
  have hsum : wA * 1000 + wF * 1000 + wR * 1000 + wC * 1000 = (wA + wF + wR + wC) * 1000 := by
    simp [Nat.add_mul]
  rw [hw] at hsum
  omega

/-- Monotonicity helper: `Nat.log2` is non-decreasing on `Nat` (choice-free). -/
theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have ha1 := (Nat.log2_eq_iff ha).mp rfl
    have hb1 := (Nat.log2_eq_iff hb).mp rfl
    have hpow : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) :=
      Nat.lt_of_le_of_lt (Nat.le_trans ha1.1 hab) hb1.2
    by_cases hlt : Nat.log2 b < Nat.log2 a
    · have hpow2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by omega) hlt
      omega
    · omega

/-- Helper: `min c ·` is monotone on `Nat`. -/
theorem nat_min_mono_right {c a b : Nat} (h : a ≤ b) : min c a ≤ min c b := by
  omega

/-- `ASOI` is monotone non-decreasing in `frozenPdfs`. -/
theorem asoi_mono_pdfs (m : EntityMetrics) (p : Nat) (hp : m.frozenPdfs ≤ p) :
    asoi m ≤ asoi { m with frozenPdfs := p } := by
  unfold asoi fidelityPts
  dsimp only
  have hmul : m.frozenPdfs * 25 ≤ p * 25 := Nat.mul_le_mul_right 25 hp
  have hmin : min 250 (m.frozenPdfs * 25) ≤ min 250 (p * 25) := nat_min_mono_right hmul
  omega

/-- `FVTAI` is monotone non-decreasing in `independentKernels`. -/
theorem fvtai_mono_kernels (m : EntityMetrics) (k : Nat) (hk : m.independentKernels ≤ k) :
    fvtai m ≤ fvtai { m with independentKernels := k } := by
  unfold fvtai
  dsimp only
  have hmul : m.independentKernels * 42 ≤ k * 42 := Nat.mul_le_mul_right 42 hk
  have hmin : min 250 (m.independentKernels * 42) ≤ min 250 (k * 42) := nat_min_mono_right hmul
  omega

/-- `FVTAI` is monotone non-decreasing in `provedTheorems`. -/
theorem fvtai_mono_theorems (m : EntityMetrics) (t : Nat) (ht : m.provedTheorems ≤ t) :
    fvtai m ≤ fvtai { m with provedTheorems := t } := by
  unfold fvtai
  dsimp only
  have hlog : Nat.log2 (m.provedTheorems + 1) ≤ Nat.log2 (t + 1) :=
    nat_log2_mono (Nat.add_le_add_right ht 1)
  have hdiv : (Nat.log2 (m.provedTheorems + 1) * 200) / 18 ≤ (Nat.log2 (t + 1) * 200) / 18 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right 200 hlog)
  have hmin : min 200 ((Nat.log2 (m.provedTheorems + 1) * 200) / 18) ≤
      min 200 ((Nat.log2 (t + 1) * 200) / 18) := nat_min_mono_right hdiv
  omega

/-- `RSEI` is monotone non-decreasing in `oracleLanguages`. -/
theorem rsei_mono_oracles (m : EntityMetrics) (o : Nat) (ho : m.oracleLanguages ≤ o) :
    rsei m ≤ rsei { m with oracleLanguages := o } := by
  unfold rsei
  dsimp only
  have hmul : m.oracleLanguages * 32 ≤ o * 32 := Nat.mul_le_mul_right 32 ho
  have hmin : min 250 (m.oracleLanguages * 32) ≤ min 250 (o * 32) := nat_min_mono_right hmul
  omega

/-- `RCTI` is monotone non-decreasing in `rawCatalogProofs`. -/
theorem rcti_mono_raw (m : EntityMetrics) (r : Nat) (hr : m.rawCatalogProofs ≤ r) :
    rcti m ≤ rcti { m with rawCatalogProofs := r } := by
  unfold rcti
  dsimp only
  have hdiv : (m.rawCatalogProofs * 400) / 2027 ≤ (r * 400) / 2027 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right 400 hr)
  have hmin : min 400 ((m.rawCatalogProofs * 400) / 2027) ≤ min 400 ((r * 400) / 2027) :=
    nat_min_mono_right hdiv
  omega

/-- Exact computed scores for unified Dec 5 `0thernes` matching `data/scorecard.json`. -/
theorem othernes_scores_exact :
    asoi othernesMetrics = 1000 ∧
    fvtai othernesMetrics = 939 ∧
    rsei othernesMetrics = 984 ∧
    rcti othernesMetrics = 37 ∧
    ormec1000 othernesMetrics stdWA stdWF stdWR stdWC = 83325 := by
  decide

/-- Exact computed scores for all 14 LTS benchmark leaders matching `data/scorecard.json`. -/
theorem lts_benchmarks_scores_exact :
    (asoi marcusbuffettMetrics = 238 ∧ fvtai marcusbuffettMetrics = 247 ∧ rsei marcusbuffettMetrics = 62 ∧
      rcti marcusbuffettMetrics = 716 ∧ ormec1000 marcusbuffettMetrics 30 30 25 15 = 26840) ∧
    (asoi jleguinaMetrics = 198 ∧ fvtai jleguinaMetrics = 247 ∧ rsei jleguinaMetrics = 62 ∧
      rcti jleguinaMetrics = 719 ∧ ormec1000 jleguinaMetrics 30 30 25 15 = 25685) ∧
    (asoi genboxMetrics = 131 ∧ fvtai genboxMetrics = 236 ∧ rsei genboxMetrics = 62 ∧
      rcti genboxMetrics = 535 ∧ ormec1000 genboxMetrics 30 30 25 15 = 20585) ∧
    (asoi ivillarMetrics = 181 ∧ fvtai ivillarMetrics = 236 ∧ rsei ivillarMetrics = 62 ∧
      rcti ivillarMetrics = 468 ∧ ormec1000 ivillarMetrics 30 30 25 15 = 21080) ∧
    (asoi xor2kMetrics = 187 ∧ fvtai xor2kMetrics = 236 ∧ rsei xor2kMetrics = 62 ∧
      rcti xor2kMetrics = 357 ∧ ormec1000 xor2kMetrics 30 30 25 15 = 19595) ∧
    (asoi volkopatMetrics = 231 ∧ fvtai volkopatMetrics = 236 ∧ rsei volkopatMetrics = 62 ∧
      rcti volkopatMetrics = 251 ∧ ormec1000 volkopatMetrics 30 30 25 15 = 19325) ∧
    (asoi dogaozdenMetrics = 121 ∧ fvtai dogaozdenMetrics = 225 ∧ rsei dogaozdenMetrics = 62 ∧
      rcti dogaozdenMetrics = 398 ∧ ormec1000 dogaozdenMetrics 30 30 25 15 = 17900) ∧
    (asoi mapikaMetrics = 286 ∧ fvtai mapikaMetrics = 203 ∧ rsei mapikaMetrics = 62 ∧
      rcti mapikaMetrics = 41 ∧ ormec1000 mapikaMetrics 30 30 25 15 = 16835) ∧
    (asoi coracleUsMetrics = 340 ∧ fvtai coracleUsMetrics = 180 ∧ rsei coracleUsMetrics = 62 ∧
      rcti coracleUsMetrics = 14 ∧ ormec1000 coracleUsMetrics 30 30 25 15 = 17360) ∧
    (asoi tatashbarMetrics = 340 ∧ fvtai tatashbarMetrics = 180 ∧ rsei tatashbarMetrics = 62 ∧
      rcti tatashbarMetrics = 5 ∧ ormec1000 tatashbarMetrics 30 30 25 15 = 17225) ∧
    (asoi connorandersonMetrics = 165 ∧ fvtai connorandersonMetrics = 214 ∧ rsei connorandersonMetrics = 62 ∧
      rcti connorandersonMetrics = 98 ∧ ormec1000 connorandersonMetrics 30 30 25 15 = 14390) ∧
    (asoi solfanbtcMetrics = 168 ∧ fvtai solfanbtcMetrics = 214 ∧ rsei solfanbtcMetrics = 62 ∧
      rcti solfanbtcMetrics = 96 ∧ ormec1000 solfanbtcMetrics 30 30 25 15 = 14450) ∧
    (asoi maxOtcMetrics = 57 ∧ fvtai maxOtcMetrics = 203 ∧ rsei maxOtcMetrics = 62 ∧
      rcti maxOtcMetrics = 139 ∧ ormec1000 maxOtcMetrics 30 30 25 15 = 11435) ∧
    (asoi andrewG179Metrics = 0 ∧ fvtai andrewG179Metrics = 192 ∧ rsei andrewG179Metrics = 62 ∧
      rcti andrewG179Metrics = 145 ∧ ormec1000 andrewG179Metrics 30 30 25 15 = 9485) := by
  repeat first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | constructor

private def stdBeatCheck (e : EntityMetrics) : Bool :=
  ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15

private def stdThreeXCheck (e : EntityMetrics) : Bool :=
  3 * ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15

private theorem ltsBenchmarks_stdBeatCheck :
    ltsBenchmarks.all stdBeatCheck = true := by
  decide

private theorem ltsBenchmarks_stdThreeXCheck :
    ltsBenchmarks.all stdThreeXCheck = true := by
  decide

/-- Under baseline weights `(30, 30, 25, 15)`, `0thernes` strictly beats every LTS benchmark leader. -/
theorem othernes_beats_all_standard :
    ∀ e ∈ ltsBenchmarks,
      ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15 := by
  intro e he
  have h := List.all_eq_true.mp ltsBenchmarks_stdBeatCheck e he
  unfold stdBeatCheck at h
  exact decide_eq_true_eq.mp h

/-- Under baseline weights `(30, 30, 25, 15)`, `0thernes` exceeds `3x` every LTS benchmark leader (`83,325 > 3 * 26,840`). -/
theorem othernes_gt_3x_all_standard :
    ∀ e ∈ ltsBenchmarks,
      3 * ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15 := by
  intro e he
  have h := List.all_eq_true.mp ltsBenchmarks_stdThreeXCheck e he
  unfold stdThreeXCheck at h
  exact decide_eq_true_eq.mp h

/-- General algebraic vertex-dominance lemma over the natural-number simplex `wC ≤ 50`.
If `a0 - a1 ≥ 683`, `f0 - f1 ≥ 683`, `r0 - r1 ≥ 683`, and `c1 - c0 ≤ 682`, then
`wA + wF + wR ≥ 50 ≥ wC` forces strict weighted dominance because `683 * 50 = 34150 > 34100 = 682 * 50`. -/
theorem simplex_dominance_sufficient
    {a0 f0 r0 c0 a1 f1 r1 c1 : Nat}
    (ha : a1 + 683 ≤ a0)
    (hf : f1 + 683 ≤ f0)
    (hr : r1 + 683 ≤ r0)
    (hc : c1 ≤ c0 + 682)
    {wA wF wR wC : Nat}
    (hsum : wA + wF + wR + wC = 100)
    (hwC : wC ≤ 50) :
    wA * a1 + wF * f1 + wR * r1 + wC * c1 <
    wA * a0 + wF * f0 + wR * r0 + wC * c0 := by
  have hA : wA * a1 + wA * 683 ≤ wA * a0 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left wA ha
  have hF : wF * f1 + wF * 683 ≤ wF * f0 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left wF hf
  have hR : wR * r1 + wR * 683 ≤ wR * r0 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left wR hr
  have hC : wC * c1 ≤ wC * c0 + wC * 682 := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left wC hc
  have hRem : 50 ≤ wA + wF + wR := by omega
  have hGap1 : 50 * 683 ≤ (wA + wF + wR) * 683 := Nat.mul_le_mul_right 683 hRem
  have hGap2 : wC * 682 ≤ 50 * 682 := Nat.mul_le_mul_right 682 hwC
  have hDist : (wA + wF + wR) * 683 = wA * 683 + wF * 683 + wR * 683 := by
    simp [Nat.add_mul]
  omega

/-- Strict componentwise dominance across all four axes implies universal simplex dominance for all weights summing to `100`. -/
theorem componentwise_strict_dominance
    {a0 f0 r0 c0 a1 f1 r1 c1 : Nat}
    (ha : a1 < a0) (hf : f1 < f0) (hr : r1 < r0) (hc : c1 < c0)
    {wA wF wR wC : Nat} (hsum : wA + wF + wR + wC = 100) :
    wA * a1 + wF * f1 + wR * r1 + wC * c1 <
    wA * a0 + wF * f0 + wR * r0 + wC * c0 := by
  have hA : wA * a1 + wA ≤ wA * a0 := by
    have ha1 : a1 + 1 ≤ a0 := ha
    have hm := Nat.mul_le_mul_left wA ha1
    rw [Nat.mul_add, Nat.mul_one] at hm
    exact hm
  have hF : wF * f1 + wF ≤ wF * f0 := by
    have hf1 : f1 + 1 ≤ f0 := hf
    have hm := Nat.mul_le_mul_left wF hf1
    rw [Nat.mul_add, Nat.mul_one] at hm
    exact hm
  have hR : wR * r1 + wR ≤ wR * r0 := by
    have hr1 : r1 + 1 ≤ r0 := hr
    have hm := Nat.mul_le_mul_left wR hr1
    rw [Nat.mul_add, Nat.mul_one] at hm
    exact hm
  have hC : wC * c1 + wC ≤ wC * c0 := by
    have hc1 : c1 + 1 ≤ c0 := hc
    have hm := Nat.mul_le_mul_left wC hc1
    rw [Nat.mul_add, Nat.mul_one] at hm
    exact hm
  omega

private def simplexGapPredicate (e : EntityMetrics) : Bool :=
  (asoi e + 683 ≤ asoi othernesMetrics &&
   fvtai e + 683 ≤ fvtai othernesMetrics &&
   rsei e + 683 ≤ rsei othernesMetrics &&
   rcti e ≤ rcti othernesMetrics + 682) ||
  (asoi e < asoi othernesMetrics &&
   fvtai e < fvtai othernesMetrics &&
   rsei e < rsei othernesMetrics &&
   rcti e < rcti othernesMetrics)

private theorem ltsBenchmarks_simplexGap :
    ltsBenchmarks.all simplexGapPredicate = true := by
  decide

/-- Universal Simplex Dominance Theorem: across EVERY integer weight vector
`(wA, wF, wR, wC)` summing to `100` with throughput weight `wC ≤ 50`,
unified `0thernes` strictly dominates EVERY one of the 14 benchmark LTS leaders. -/
theorem othernes_dominates_simplex_le50 :
    ∀ wA wF wR wC : Nat,
      wA + wF + wR + wC = 100 →
      wC ≤ 50 →
      ∀ e ∈ ltsBenchmarks,
        ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC := by
  intro wA wF wR wC hsum hwC e he
  unfold ormec1000
  have hbool := List.all_eq_true.mp ltsBenchmarks_simplexGap e he
  unfold simplexGapPredicate at hbool
  rcases Bool.or_eq_true_iff.mp hbool with hgap | hstrict
  · rcases Bool.and_eq_true_iff.mp hgap with ⟨h123, h4⟩
    rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    exact simplex_dominance_sufficient
      (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      (decide_eq_true_eq.mp h3) (decide_eq_true_eq.mp h4) hsum hwC
  · rcases Bool.and_eq_true_iff.mp hstrict with ⟨h123, h4⟩
    rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    exact componentwise_strict_dominance
      (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      (decide_eq_true_eq.mp h3) (decide_eq_true_eq.mp h4) hsum

end

end Right2SolveScoring
