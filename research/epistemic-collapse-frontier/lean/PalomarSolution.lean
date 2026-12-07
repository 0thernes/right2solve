import LtsEpistemic

/-!
# Palomar Complete Solution (`PalomarSolution.lean`)

Proves `epistemic_collapse_master_theorem` matching `PalomarChallenge.lean` type-for-type
with ZERO `sorry` and ZERO `Classical.choice`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Palomar

open LtsEpistemic.Link1
open LtsEpistemic.Link2
open LtsEpistemic.Link3
open LtsEpistemic.Link4
open LtsEpistemic.Link5

theorem epistemic_collapse_master_theorem :
    (∃ K : Kernel 3 3, IsMarkov K ∧ ¬ (RegularScaleIdentifiable K ↔ GlobalPmfIdentifiable K)) ∧
    (∀ (n : Nat) (K : Kernel n n), IsUpperTriangularEdge K →
      ∀ (F G : Prior n), PriorEq (bind K F) (bind K G) → PriorEq F G) ∧
    (∀ (R : CRing) (n : Nat), CLDimLT (PolyCRing R) (n + 1) → CLDimLT R n) ∧
    (∀ (F : DField), CLDimLT (PolyCRing F.toCRing) 2 ∧ ¬ CLDimLT (PolyCRing F.toCRing) 1) ∧
    (∀ (d : Nat) (σ : Bool) (t : HaarTree d),
      ZSqrt2.mul (ZSqrt2.signZ2 σ) (haarSignedSum σ t (kuniskyPath σ t)) =
        ZSqrt2.sub (ZSqrt2.mul ZSqrt2.onePlusSqrt2 (ZSqrt2.pow ZSqrt2.sqrt2 d)) ZSqrt2.sqrt2) ∧
    (∀ N i : Nat, 2 * N + 1 < i →
      paperPeak N i + 1 ≤ i ∧ absLLt N i (paperPeak N i) (paperPeak N i + 1)) ∧
    (∀ N i : Nat, 2 * N + 1 < i →
      truePeak N i ≤ i ∧
      (∀ j : Nat, j ≤ i → absLLe N i j (truePeak N i)) ∧
      (∀ j : Nat, j ≤ i → j ≠ truePeak N i → absLLt N i j (truePeak N i))) ∧
    (∀ openHours confirms objects : Nat,
      1 ≤ objects → ltsWillRecord ltsPolicy703 openHours confirms objects = false) ∧
    ((runBuggy charQuoteWitness).inStr = true ∧ (runPatched charQuoteWitness).inLineComment = true) :=
  ⟨lts_asymmetry_loophole_refutation,
   triangular_edge_global_identifiability,
   cl_poly_down_universal,
   cl_poly_field_exact_dim_one,
   kunisky_haar_discrepancy_all_depths,
   lem_conv2_universal_refutation,
   lem_conv2_repaired_unique_global_peak,
   lts_review_vote_single_objector_veto,
   ⟨lexer_char_literal_desync_703e2bea.1, lexer_char_literal_desync_703e2bea.2.2.2.2⟩⟩

end LtsEpistemic.Palomar
