import LtsEpistemic

/-!
# Adversarial & Boundary Regression Tests (`AdversarialTests.lean`)

Verifies counterexamples, sharp boundaries, negative instances, and exact small-case identities
across all 5 modules of `LtsEpistemic` without `Classical.choice` or `sorry`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.AdversarialTests

open LtsEpistemic.RatQ
open LtsEpistemic.Link1
open LtsEpistemic.Link2
open LtsEpistemic.Link3
open LtsEpistemic.Link4
open LtsEpistemic.Link5

/-- Adversarial test 1: distinct non-regular Dirac priors collide under `K_asym`. -/
theorem adv_link1_dirac_collision :
    ¬ eqQ (F_dirac1 ⟨1, by omega⟩) (G_dirac2 ⟨1, by omega⟩) ∧
    eqQ (bind K_asym F_dirac1 ⟨0, by omega⟩) (bind K_asym G_dirac2 ⟨0, by omega⟩) ∧
    eqQ (bind K_asym F_dirac1 ⟨1, by omega⟩) (bind K_asym G_dirac2 ⟨1, by omega⟩) ∧
    eqQ (bind K_asym F_dirac1 ⟨2, by omega⟩) (bind K_asym G_dirac2 ⟨2, by omega⟩) := by
  decide

/-- Adversarial test 2: distinct strictly-positive regular priors collide under strictly-positive `K_deg`. -/
theorem adv_link1_regular_collision :
    ¬ eqQ (F_reg1 ⟨0, by omega⟩) (F_reg2 ⟨0, by omega⟩) ∧
    eqQ (bind K_deg F_reg1 ⟨0, by omega⟩) (bind K_deg F_reg2 ⟨0, by omega⟩) ∧
    eqQ (bind K_deg F_reg1 ⟨1, by omega⟩) (bind K_deg F_reg2 ⟨1, by omega⟩) ∧
    eqQ (bind K_deg F_reg1 ⟨2, by omega⟩) (bind K_deg F_reg2 ⟨2, by omega⟩) := by
  decide

/-- Adversarial test 3: trivial ring `Unit` DOES satisfy `CLDimLT trivialCRing 0` (sharp boundary). -/
def trivialCRing : CRing where
  carrier := Unit
  zero := ()
  one := ()
  add _ _ := ()
  neg _ := ()
  mul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl
  one_mul _ := rfl
  mul_add _ _ _ := rfl

theorem adv_link2_trivial_ring_dim_lt_zero : CLDimLT trivialCRing 0 :=
  (cl_dim_zero_iff_trivial trivialCRing).mpr rfl

/-- Adversarial test 4: `ZSqrt2` negative-order boundary (`√2 < 3/2` i.e. `2√2 < 3`, and `7 < 5√2`). -/
theorem adv_link3_zsqrt2_order_sharpness :
    ZSqrt2.ltZ2 (ZSqrt2.mul (ZSqrt2.ofInt 2) ZSqrt2.sqrt2) (ZSqrt2.ofInt 3) ∧
    ZSqrt2.ltZ2 (ZSqrt2.ofInt 7) (ZSqrt2.mul (ZSqrt2.ofInt 5) ZSqrt2.sqrt2) ∧
    ¬ ZSqrt2.leZ2 (ZSqrt2.ofInt 3) (ZSqrt2.mul (ZSqrt2.ofInt 2) ZSqrt2.sqrt2) := by
  decide

/-- Adversarial test 5: `lem-conv2` fails across multiple `(N, i)` pairs beyond `(1, 4)`, including
`(0, 2)`, `(0, 3)`, `(1, 5)`, `(2, 6)`, `(3, 8)`. -/
theorem adv_link4_multi_counterexamples :
    absLLt 0 2 (paperPeak 0 2) (paperPeak 0 2 + 1) ∧
    absLLt 0 3 (paperPeak 0 3) (paperPeak 0 3 + 1) ∧
    absLLt 1 5 (paperPeak 1 5) (paperPeak 1 5 + 1) ∧
    absLLt 2 6 (paperPeak 2 6) (paperPeak 2 6 + 1) ∧
    absLLt 3 8 (paperPeak 3 8) (paperPeak 3 8 + 1) := by
  decide

/-- Adversarial test 6: `review_vote.py` blocks even with 10,000 confirms and 1,000 hours open
whenever 1 eligible objector posts `/object`, whereas `repairedWillRecord` unblocks at 3 confirms. -/
theorem adv_link5_veto_vs_supermajority :
    ltsWillRecord ltsPolicy703 1000 10000 1 = false ∧
    repairedWillRecord ltsPolicy703 24 2 1 = false ∧
    repairedWillRecord ltsPolicy703 24 3 1 = true ∧
    repairedWillRecord ltsPolicy703 24 5 2 = false ∧
    repairedWillRecord ltsPolicy703 24 6 2 = true := by
  decide

end LtsEpistemic.AdversarialTests
