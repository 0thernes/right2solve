-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  NonVacuity.lean — Explicit Constructive Witnesses Proving Non-Vacuity
  of Every Major Hypothesis and Invariant Class.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier

namespace LtsFrontier.NonVacuity

open LtsFrontier.Mo474314Refutation
open LtsFrontier.KaprekarCore
open LtsFrontier.KaprekarHomogeneous
open LtsFrontier.KaprekarCycles

/-- Non-vacuity witness: `graphR` and `graphG` have nontrivial concrete edges and vertices. -/
theorem witness_mo474314_nontrivial :
    adjR ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧
    adjG (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨3, by omega⟩) = true ∧
    degG (Sum.inl ⟨6, by omega⟩) = 7 := by
  decide

/-- Non-vacuity witness: concrete homogeneous period-2 and period-3 orbits in `{2*u ≤ v4}`. -/
theorem witness_homogeneous_period2_and_period3 :
    let x2 : HVec := ⟨1, 4, 4, 4, 2⟩
    let x3 : HVec := ⟨4, 5, 6, 7, 2⟩
    homogIter 2 x2 = x2 ∧ homogStep x2 ≠ x2 ∧
    homogIter 3 x3 = x3 ∧ homogStep x3 ≠ x3 ∧ homogIter 2 x3 ≠ x3 := by
  decide

/-- Non-vacuity witness: concrete 11-digit 5-cycle, 8-digit unbalanced 3-cycle,
10-digit balanced 3-cycle, and 6-digit 7-cycle. -/
theorem witness_concrete_kaprekar_cycles :
    (fiveFam ⟨0, by omega⟩ 0 0).width = 11 ∧
    (fiveFam ⟨5, by omega⟩ 1 2).width = 30 ∧
    (unbal3_s0 0 0 0).width = 8 ∧
    (bal3Canon 0 0 0 0 0 0).width = 10 ∧
    (sevenFam 0).width = 6 ∧
    (sevenFam 3).width = 12 := by
  decide

end LtsFrontier.NonVacuity
