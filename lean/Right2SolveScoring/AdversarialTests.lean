module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring.Definitions
public import Right2SolveScoring.Dominance

/-!
# Adversarial Boundary & Honest-Loss Refutations (`Right2SolveScoring.AdversarialTests`)

Kernel-checked refutations proving that:
1. At pure speed throughput (`wC = 100`), LTS `#1` (`jleguina`) and `marcusbuffett`
   strictly beat `0thernes` (`jleguina_beats_othernes_at_pure_rcti`,
   `marcusbuffett_beats_othernes_at_pure_rcti`).
2. `wC ≤ 50` in `othernes_dominates_simplex_le50` is **sharp**: at `wC = 51` (`(0, 49, 0, 51)`)
   and `wC = 100`, universal dominance is provably `False`.
3. The upper bounds `asoi ≤ 1000` and `ormec1000 ≤ 100000` are tight (tighter `999` / `99999`
   caps are provably `False`).
4. Not every LTS leader has positive `fidelityPts` (`AndrewG179` has `0`).
-/

namespace Right2SolveScoring.AdversarialTests

@[expose] public section

open Right2SolveScoring

/-- Honest speed-crossover theorem: under pure throughput weight `wC = 100`, `jleguina` strictly beats `0thernes` (`71,900 > 3,700`). -/
theorem jleguina_beats_othernes_at_pure_rcti :
    ormec1000 othernesMetrics 0 0 0 100 < ormec1000 jleguinaMetrics 0 0 0 100 := by
  decide

/-- Honest speed-crossover theorem: under pure throughput weight `wC = 100`, `marcusbuffett` strictly beats `0thernes` (`71,600 > 3,700`). -/
theorem marcusbuffett_beats_othernes_at_pure_rcti :
    ormec1000 othernesMetrics 0 0 0 100 < ormec1000 marcusbuffettMetrics 0 0 0 100 := by
  decide

/-- Refutes universal simplex dominance across `wC ≤ 100` (witnessed by `jleguina` at `(0, 0, 0, 100)`). -/
theorem not_simplex_dominance_at_wC_100 :
    ¬ (∀ wA wF wR wC : Nat,
        wA + wF + wR + wC = 100 →
        wC ≤ 100 →
        ∀ e ∈ ltsBenchmarks,
          ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) := by
  intro h
  have hmem : jleguinaMetrics ∈ ltsBenchmarks := by decide
  have hbad := h 0 0 0 100 (by decide) (by decide) jleguinaMetrics hmem
  have hgood := jleguina_beats_othernes_at_pure_rcti
  omega

/-- Sharp threshold refutation: `wC ≤ 51` already fails at `(0, 49, 0, 51)` (`jleguina = 48,772 > othernes = 47,898`). -/
theorem not_simplex_dominance_at_wC_51 :
    ¬ (∀ wA wF wR wC : Nat,
        wA + wF + wR + wC = 100 →
        wC ≤ 51 →
        ∀ e ∈ ltsBenchmarks,
          ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC) := by
  intro h
  have hmem : jleguinaMetrics ∈ ltsBenchmarks := by decide
  have hbad := h 0 49 0 51 (by decide) (by decide) jleguinaMetrics hmem
  have hflip : ormec1000 othernesMetrics 0 49 0 51 < ormec1000 jleguinaMetrics 0 49 0 51 := by decide
  omega

/-- Tightness refutation: `asoi` cannot be bounded by `999` (`othernesMetrics` achieves `1000`). -/
theorem refute_asoi_tighter_cap_999 :
    ¬ (∀ m : EntityMetrics, m.flaggedBogus ≤ m.reviewedTotal → asoi m ≤ 999) := by
  intro h
  have hbad := h othernesMetrics (by decide)
  have heq : asoi othernesMetrics = 1000 := rfl
  omega

/-- Tightness refutation: `ormec1000` cannot be bounded by `99999` (`asoi = 1000` at `(100, 0, 0, 0)` reaches `100000`). -/
theorem refute_ormec_tighter_cap_99999 :
    ¬ (∀ m : EntityMetrics, m.validBounds →
        ∀ wA wF wR wC : Nat, wA + wF + wR + wC = 100 → ormec1000 m wA wF wR wC ≤ 99999) := by
  intro h
  have hval : othernesMetrics.validBounds := ⟨by decide, by decide, by decide, by decide⟩
  have hbad := h othernesMetrics hval 100 0 0 0 (by decide)
  have heq : ormec1000 othernesMetrics 100 0 0 0 = 100000 := by decide
  omega

/-- Refutes the claim that every LTS benchmark leader holds positive signal-to-noise fidelity (`AndrewG179` has `0`). -/
theorem refute_lts_all_positive_fidelity :
    ¬ (∀ e ∈ ltsBenchmarks, 0 < fidelityPts e) := by
  intro h
  have hmem : andrewG179Metrics ∈ ltsBenchmarks := by decide
  have hbad := h andrewG179Metrics hmem
  have hz : fidelityPts andrewG179Metrics = 0 := rfl
  omega

end

end Right2SolveScoring.AdversarialTests
