-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  AdversarialTests.lean — Negative Counterexample Checks Ensuring No
  Over-Strong or Vacuous Statements Pass.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier

namespace LtsFrontier.AdversarialTests

open LtsFrontier.Mo474314Refutation
open LtsFrontier.KaprekarCore
open LtsFrontier.KaprekarHomogeneous
open LtsFrontier.KaprekarCycles

/-- Adversarial check 1: `graphG` is NOT 4-connected, and `graphR` IS 4-colorable. -/
theorem adversarial_graphR_not_counterexample_to_5col :
    ValidColoring adjR 4 colorR ∧ ¬ VertexConnected adjG 4 :=
  ⟨graphR_four_colorable, graphG_not_four_connected⟩

/-- Adversarial check 2: Both branches of the homogeneous dichotomy (`period 2 ∨ period 3`)
are strictly necessary and non-redundant. -/
theorem adversarial_dichotomy_both_branches_necessary :
    let x2 : HVec := ⟨1, 4, 4, 4, 2⟩
    let x3 : HVec := ⟨4, 5, 6, 7, 2⟩
    (homogIter 2 x2 = x2 ∧ homogIter 3 x2 ≠ x2) ∧
    (homogIter 3 x3 = x3 ∧ homogIter 2 x3 ≠ x3) := by
  decide

/-- Adversarial check 3: `unbal3_s0 0 0 0` is genuinely unbalanced while `bal3Canon 0 0 0 0 0 0`
is genuinely balanced. -/
theorem adversarial_balanced_unbalanced_strictly_separate :
    ¬isBalanced (unbal3_s0 0 0 0) ∧ isBalanced (bal3Canon 0 0 0 0 0 0) :=
  ⟨(unbal3_exact_period3 0 0 0).2.1, (bal3Canon_exact_period3 0 0 0 0 0 0).1⟩

/-- Adversarial check 4: Outside `{2*u ≤ v4}`, `u` can strictly drop in one step (`u' < u`). -/
theorem adversarial_u_can_strictly_drop :
    let x : HVec := ⟨2, 0, 0, 0, 2⟩
    (homogStep x).u < x.u := by
  decide

end LtsFrontier.AdversarialTests
