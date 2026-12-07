import LtsEpistemic

/-!
# Complete Machine-Checked Solutions (`Solution.lean`)

Matches every signature in `Challenge.lean` verbatim with ZERO `sorry` and ZERO `Classical.choice`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Solution

open LtsEpistemic.Link1
open LtsEpistemic.Link2
open LtsEpistemic.Link3
open LtsEpistemic.Link4
open LtsEpistemic.Link5

theorem target_link1_asymmetry_refutation :
    ∃ K : Kernel 3 3, IsMarkov K ∧ ¬ (RegularScaleIdentifiable K ↔ GlobalPmfIdentifiable K) :=
  lts_asymmetry_loophole_refutation

theorem target_link1_triangular_identifiability :
    ∀ (n : Nat) (K : Kernel n n), IsUpperTriangularEdge K →
      ∀ (F G : Prior n), PriorEq (bind K F) (bind K G) → PriorEq F G :=
  triangular_edge_global_identifiability

theorem target_link1_regular_nonidentifiability_sharp :
    ∃ K : Kernel 3 3, IsMarkov K ∧ (∀ i j : Fin 3, RatQ.ltQ RatQ.zero (K i j)) ∧
      ¬ RegularScaleIdentifiable K :=
  regular_interior_nonidentifiability_sharp

theorem target_link2_poly_down_universal :
    ∀ (R : CRing) (n : Nat), CLDimLT (PolyCRing R) (n + 1) → CLDimLT R n :=
  cl_poly_down_universal

theorem target_link2_poly_field_exact_dim_one :
    ∀ (F : DField), CLDimLT (PolyCRing F.toCRing) 2 ∧ ¬ CLDimLT (PolyCRing F.toCRing) 1 :=
  cl_poly_field_exact_dim_one

theorem target_link3_komlos_dim1_upper :
    ∀ (M : Nat) (vs : List Int),
      (∀ v, v ∈ vs → -(M : Int) ≤ v ∧ v ≤ (M : Int)) →
      ∃ ss : List Int, allUnitSigns ss ∧
        -(M : Int) ≤ signedSum1 ss vs ∧ signedSum1 ss vs ≤ (M : Int) :=
  komlos_dim1_exact_upper

theorem target_link3_kunisky_haar_all_depths :
    ∀ (d : Nat) (σ : Bool) (t : HaarTree d),
      ZSqrt2.mul (ZSqrt2.signZ2 σ) (haarSignedSum σ t (kuniskyPath σ t)) =
        ZSqrt2.sub (ZSqrt2.mul ZSqrt2.onePlusSqrt2 (ZSqrt2.pow ZSqrt2.sqrt2 d)) ZSqrt2.sqrt2 :=
  kunisky_haar_discrepancy_all_depths

theorem target_link4_lem_conv2_universal_refutation :
    ∀ N i : Nat, 2 * N + 1 < i →
      paperPeak N i + 1 ≤ i ∧ absLLt N i (paperPeak N i) (paperPeak N i + 1) :=
  lem_conv2_universal_refutation

theorem target_link4_lem_conv2_repaired_unique_peak :
    ∀ N i : Nat, 2 * N + 1 < i →
      truePeak N i ≤ i ∧
      (∀ j : Nat, j ≤ i → absLLe N i j (truePeak N i)) ∧
      (∀ j : Nat, j ≤ i → j ≠ truePeak N i → absLLt N i j (truePeak N i)) :=
  lem_conv2_repaired_unique_global_peak

theorem target_link5_single_objector_veto :
    ∀ (openHours confirms objects : Nat),
      1 ≤ objects → ltsWillRecord ltsPolicy703 openHours confirms objects = false :=
  lts_review_vote_single_objector_veto

theorem target_link5_lexer_char_desync :
    (runBuggy charQuoteWitness).inStr = true ∧
    (runBuggy charQuoteWitness).inLineComment = false ∧
    (runPatched charQuoteWitness).inStr = false ∧
    (runPatched charQuoteWitness).inChar = false ∧
    (runPatched charQuoteWitness).inLineComment = true :=
  lexer_char_literal_desync_703e2bea

end LtsEpistemic.Solution
