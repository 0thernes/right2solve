module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSFormalErrata.OrderInvariantRepair
public import LTSFormalErrata.PolarityCollapse
public import LTSFormalErrata.ManinRepair
public import LTSFormalErrata.BostTopologyRepair
public import LTSFormalErrata.HolyhedronRepair
public import LTSFormalErrata.LintAndPlaceholderSoundness
public import LTSFormalErrata.QuantumAuditBridge

/-!
# Adversarial & Boundary Obstruction Tests (`LTSFormalErrata.AdversarialTests`)

Kernel-checked negative tests confirming that removing or weakening the repaired guards
in Links 1–7 immediately triggers concrete counterexamples.
-/

@[expose] public section

namespace LTSFormalErrata.AdversarialTests

open LTSFormalErrata.OrderInvariantRepair
open LTSFormalErrata.PolarityCollapse
open LTSFormalErrata.ManinRepair
open LTSFormalErrata.BostTopologyRepair
open LTSFormalErrata.HolyhedronRepair
open LTSFormalErrata.LintAndPlaceholderSoundness
open LTSFormalErrata.QuantumAuditBridge

/-- Adversarial test 1 (Link 1): LTS's `ltsPhi` gives different truth values under `stdLinOrd 2`
    vs `revLinOrd 2` on `labels0`, witnessing why `repaired_lts_phi_not_order_invariant` holds. -/
theorem adv_e1_order_flip :
    evalOrd labels0 (stdLinOrd 2).lt emptyEnv ltsPhi = true ∧
    evalOrd labels0 (revLinOrd 2).lt emptyEnv ltsPhi = false := by decide

/-- Adversarial test 2 (Link 2): a constant collapse map on `Fin 2` cannot be a
    `UnitaryEvolutionModel` (blocks irreversible black-hole deletion in `E3` repair). -/
theorem adv_e3_constant_map_not_unitary :
    ¬ ∃ U : UnitaryEvolutionModel (Fin 2), ∀ x, U.forward x = ⟨0, by decide⟩ := by
  rintro ⟨U, hconst⟩
  have h01 : U.forward ⟨0, by decide⟩ = U.forward ⟨1, by decide⟩ :=
    (hconst _).trans (hconst _).symm
  have heq : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := repaired_unitary_reversible U h01
  have hval : (0 : Nat) = 1 := congrArg Fin.val heq
  exact absurd hval (by decide)

/-- Adversarial test 3 (Link 3): dropping `n ≥ 2` violates Manin linear growth already at `M = 2`. -/
theorem adv_e4_n1_fails_at_M2 : ¬ (2 ^ 2 ≤ 2 * degenerateZeroLocusCount 2) :=
  lts_manin_n1_violates_linear_growth 2 (by decide)

/-- Adversarial test 4 (Link 4): discrete `Fin 2` is `T1` and Hausdorff, so it CANNOT be connected. -/
theorem adv_e5_t1_fin2_not_connected :
    ∀ τ : FinTopo 2, IsT1 τ → ¬ IsConnected τ := by
  intro τ ht1 hconn
  have hle := finite_t1_connected_card_le_one τ ht1 hconn
  omega

/-- Adversarial test 5 (Link 5): the buggy precedence guard admits the adjacent wrap-around pair
    `(0, n - 1)` for concrete `n = 3, 4, 5, 100`, while the repaired guard excludes all of them. -/
theorem adv_e6_wraparound_cases :
    (buggyNonAdj 3 0 2 ∧ ¬ repairedNonAdj 3 0 2) ∧
    (buggyNonAdj 4 0 3 ∧ ¬ repairedNonAdj 4 0 3) ∧
    (buggyNonAdj 5 0 4 ∧ ¬ repairedNonAdj 5 0 4) ∧
    (buggyNonAdj 100 0 99 ∧ ¬ repairedNonAdj 100 0 99) :=
  ⟨⟨buggy_guard_admits_wraparound 3 (by decide), repaired_guard_excludes_wraparound 3 (by decide)⟩,
   ⟨buggy_guard_admits_wraparound 4 (by decide), repaired_guard_excludes_wraparound 4 (by decide)⟩,
   ⟨buggy_guard_admits_wraparound 5 (by decide), repaired_guard_excludes_wraparound 5 (by decide)⟩,
   ⟨buggy_guard_admits_wraparound 100 (by decide), repaired_guard_excludes_wraparound 100 (by decide)⟩⟩

/-- Adversarial test 6 (Link 6): concrete replay of `@Oceanswave`'s `ComplexityTheory.P_ne_NP.R1`
    inline modus-ponens reduction passes `ltsNameLint` but is caught by `repairedReductionLint`. -/
def oceanswavePneNP : ReductionSubmission :=
  mkInlineMPExploit
    "ComplexityTheory.P_ne_NP"
    (.atom "P_class_ne_NP_class_inline")
    (.atom "CircuitLowerBoundPremise")

theorem adv_e7_oceanswave_caught :
    ltsNameLint oceanswavePneNP = true ∧
    repairedReductionLint oceanswavePneNP = false := by decide

/-- Adversarial test 7 (Link 7): swapping a sign in qubit SIC vector 1 breaks equiangularity
    and completeness (confirms exact sensitivity of `qubit_sic_equiangular`). -/
def tamperedQubitSIC : Fin 4 → Vec3
  | ⟨0, _⟩ => ( 1,  1,  1)
  | ⟨1, _⟩ => ( 1,  1, -1)
  | ⟨2, _⟩ => (-1,  1, -1)
  | ⟨3, _⟩ => (-1, -1,  1)

theorem adv_e9_tampered_sic_not_equiangular :
    3 + dot3 (tamperedQubitSIC ⟨0, by decide⟩) (tamperedQubitSIC ⟨1, by decide⟩) ≠ 2 := by decide

end LTSFormalErrata.AdversarialTests
