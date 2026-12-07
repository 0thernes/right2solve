import LtsEpistemic

/-!
# Non-Vacuity Witnesses (`NonVacuity.lean`)

Proves concretely (without `Classical.choice` or `sorry`) that EVERY hypothesis in every
headline theorem of `LtsEpistemic` is inhabited by explicit non-trivial mathematical witnesses.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.NonVacuity

open LtsEpistemic.RatQ
open LtsEpistemic.Link1
open LtsEpistemic.Link2
open LtsEpistemic.Link3
open LtsEpistemic.Link4
open LtsEpistemic.Link5

/-- Explicit 2×2 upper-triangular edge-positive Markov kernel witnessing non-vacuity of
`triangular_edge_global_identifiability`. -/
def K_tri2 : Kernel 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => halfQ
  | 0, 1 => halfQ
  | 1, 1 => one
  | _, _ => zero

private theorem fin2_cases (i : Fin 2) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
  rcases i with ⟨iv, hi⟩
  have h : iv = 0 ∨ iv = 1 := by omega
  rcases h with rfl | rfl
  · left; rfl
  · right; rfl

theorem nonvac_link1_upper_triangular :
    IsMarkov K_tri2 ∧ IsUpperTriangularEdge K_tri2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases fin2_cases i with rfl | rfl <;> constructor
    · intro j; rcases fin2_cases j with rfl | rfl <;> decide
    · decide
    · intro j; rcases fin2_cases j with rfl | rfl <;> decide
    · decide
  · intro i j hlt
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp at hlt; omega
    · dsimp at hlt; omega
    · decide
    · dsimp at hlt; omega
  · intro i
    rcases fin2_cases i with rfl | rfl <;> decide

/-- Non-vacuity of Link 2: `F5` is a genuine discrete field with `dim_CL(𝔽_5) = 0` and
`dim_CL(𝔽_5[X]) = 1`. -/
theorem nonvac_link2_f5_polynomial_ring :
    CLDimLT F5.toCRing 1 ∧ ¬ CLDimLT F5.toCRing 0 ∧
    CLDimLT (PolyCRing F5.toCRing) 2 ∧ ¬ CLDimLT (PolyCRing F5.toCRing) 1 :=
  ⟨(cl_dim_field_exact_zero F5).1, (cl_dim_field_exact_zero F5).2,
   f5_poly_exact_dim_one.1, f5_poly_exact_dim_one.2⟩

/-- Non-vacuity of Link 3: concrete depth-2 `HaarTree` signing witness attaining `2 + √2`. -/
def sampleHaarTree2 : HaarTree 2 :=
  .node true (.node false .leaf .leaf) (.node true .leaf .leaf)

theorem nonvac_link3_depth2_kunisky :
    ZSqrt2.mul (ZSqrt2.signZ2 true)
      (haarSignedSum true sampleHaarTree2 (kuniskyPath true sampleHaarTree2)) =
    ⟨2, 1⟩ := by
  have h := kunisky_haar_discrepancy_all_depths 2 true sampleHaarTree2
  exact h

/-- Non-vacuity of Link 4: `(N = 0, i = 2)` and `(N = 1, i = 4)` both satisfy `2N + 1 < i`
and witness strict peak shift `paperPeak → paperPeak + 1`. -/
theorem nonvac_link4_admissible_pairs :
    (2 * 0 + 1 < 2 ∧ paperPeak 0 2 = 0 ∧ truePeak 0 2 = 1 ∧ absLLt 0 2 0 1) ∧
    (2 * 1 + 1 < 4 ∧ paperPeak 1 4 = 2 ∧ truePeak 1 4 = 3 ∧ absLLt 1 4 2 3) := by
  decide

/-- Non-vacuity of Link 5: concrete escrow transition preserves exact ledger mass `1,202,593`. -/
def sampleEscrow : EscrowLedger :=
  { confirmedOpenPts := 139966
    escrowPendingPts := 588048
    reclaimedPts     := 474579 }

theorem nonvac_link5_escrow_mass :
    sampleEscrow.totalMass = 1202593 ∧
    (settlePendingAsKnown sampleEscrow 61227).totalMass = 1202593 ∧
    (settlePendingAsKnown sampleEscrow 61227).confirmedOpenPts = 139966 := by
  decide

end LtsEpistemic.NonVacuity
