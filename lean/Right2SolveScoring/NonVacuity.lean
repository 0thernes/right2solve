module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Right2SolveScoring.Definitions
public import Right2SolveScoring.Dominance

/-!
# Constructive Non-Vacuity Witnesses (`Right2SolveScoring.NonVacuity`)

Certifies that every hypothesis bundle in `Right2SolveScoring.Dominance` (weight simplex
`wC ≤ 50`, `EntityMetrics.validBounds`, zero-reviewed edge branch, and non-empty
`ltsBenchmarks`) is inhabited by explicit concrete witnesses so no theorem holds vacuously.
-/

namespace Right2SolveScoring.NonVacuity

@[expose] public section

open Right2SolveScoring

/-- Standard weight vector `(30, 30, 25, 15)` satisfies `wA + wF + wR + wC = 100 ∧ wC ≤ 50`. -/
theorem nonvac_standard_weights_admissible :
    stdWA + stdWF + stdWR + stdWC = 100 ∧ stdWC ≤ 50 := by
  decide

/-- Simplex corner weights `(100, 0, 0, 0)` and `(0, 50, 0, 50)` inhabit the `wC ≤ 50` boundary. -/
theorem nonvac_simplex_corner_weights_admissible :
    (100 + 0 + 0 + 0 = 100 ∧ 0 ≤ 50) ∧
    (0 + 50 + 0 + 50 = 100 ∧ 50 ≤ 50) := by
  decide

/-- `othernesMetrics` satisfies `validBounds` and attains exact saturation `asoi = 1000`. -/
theorem nonvac_othernes_valid_and_saturates_asoi :
    othernesMetrics.validBounds ∧ asoi othernesMetrics = 1000 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, rfl⟩

/-- Every entity in the 15-entity evaluation cohort satisfies `validBounds`. -/
theorem nonvac_all_entities_valid :
    ∀ e ∈ allBenchmarkEntities, e.validBounds := by
  intro e he
  have h : allBenchmarkEntities.all
      (fun x => x.flaggedBogus ≤ x.reviewedTotal && x.zeroMathlibPct ≤ 100 &&
        x.choiceFreePct ≤ 100 && x.fair4rsPassed ≤ 16) = true := by
    decide
  have hb := List.all_eq_true.mp h e he
  rcases Bool.and_eq_true_iff.mp hb with ⟨h123, h4⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  exact ⟨decide_eq_true_eq.mp h1, decide_eq_true_eq.mp h2,
         decide_eq_true_eq.mp h3, decide_eq_true_eq.mp h4⟩

/-- The `ltsBenchmarks` cohort contains all 14 LTS benchmark leaders (`length = 14 > 0`). -/
theorem nonvac_lts_benchmarks_nonempty :
    ltsBenchmarks.length = 14 ∧ 0 < ltsBenchmarks.length := by
  decide

/-- Both zero-denominator and 100%-flagged boundary branches of `fidelityPts` are non-vacuously reachable. -/
theorem nonvac_fidelity_edge_branches :
    fidelityPts { othernesMetrics with reviewedTotal := 0, flaggedBogus := 0 } = 0 ∧
    fidelityPts andrewG179Metrics = 0 :=
  ⟨rfl, rfl⟩

/-- Baseline dominance holds over a non-empty cohort with strictly positive margins (`83325 > 26840`). -/
theorem nonvac_dominance_witness :
    0 < ltsBenchmarks.length ∧
    (∀ e ∈ ltsBenchmarks, ormec1000 e 30 30 25 15 < ormec1000 othernesMetrics 30 30 25 15) :=
  ⟨by decide, othernes_beats_all_standard⟩

end

end Right2SolveScoring.NonVacuity
