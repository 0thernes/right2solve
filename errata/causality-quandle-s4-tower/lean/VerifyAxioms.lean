/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import LtsCausality
import LtsCausality.NonVacuity
import LtsCausality.AdversarialTests

/-! # Axiom Audit (`VerifyAxioms.lean`)

Every headline theorem below MUST depend strictly on ZERO `Classical.choice`, ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms
(strictly `[]` or a subset of `[propext, Quot.sound]`).
-/

#print axioms LtsCausality.GroupCore.dih_metabelian
#print axioms LtsCausality.GroupCore.dih_central_by_metabelian
#print axioms LtsCausality.GroupCore.dih_hh_exact_formula
#print axioms LtsCausality.GroupCore.dih_hh_d3
#print axioms LtsCausality.GroupCore.dih_hh_d4
#print axioms LtsCausality.GroupCore.dih_hh_d5
#print axioms LtsCausality.GroupCore.dih_hh_d6
#print axioms LtsCausality.GroupCore.dih_hh_d7
#print axioms LtsCausality.GroupCore.dih_hh_d8
#print axioms LtsCausality.GroupCore.dih_hh_d9
#print axioms LtsCausality.GroupCore.fan_d5_160_refuted

#print axioms LtsCausality.AllenSwenbergClasp.claspCore_iff_variety
#print axioms LtsCausality.AllenSwenbergClasp.claspCanon_outputs_recover_wing
#print axioms LtsCausality.AllenSwenbergClasp.clasp_unique_of_central_by_metabelian
#print axioms LtsCausality.AllenSwenbergClasp.central_by_metabelian_left_inv
#print axioms LtsCausality.AllenSwenbergClasp.central_by_metabelian_right_inv
#print axioms LtsCausality.AllenSwenbergClasp.canonical_wing_in_subquandle
#print axioms LtsCausality.AllenSwenbergClasp.fan_arxiv_2509_03544_dihedral_nogo

#print axioms LtsCausality.S4CausalityTower.SL23.sl23_central_by_metabelian
#print axioms LtsCausality.S4CausalityTower.SL23.sl23_causality_nogo
#print axioms LtsCausality.S4CausalityTower.SL23.sl23_hhCount_eq_1824
#print axioms LtsCausality.S4CausalityTower.S4.v4Embed_mul_mem_claspVariety
#print axioms LtsCausality.S4CausalityTower.S4.s4Clasp_outputs_recover_wing
#print axioms LtsCausality.S4CausalityTower.S4.s4Clasp_injective
#print axioms LtsCausality.S4CausalityTower.S4.s4ASm_left_inv
#print axioms LtsCausality.S4CausalityTower.S4.s4ASm_right_inv
#print axioms LtsCausality.S4CausalityTower.S4.s4_exponential_tower_exact
#print axioms LtsCausality.S4CausalityTower.S4.s4_tower_values_0_to_4
#print axioms LtsCausality.S4CausalityTower.S4.s4_strict_monotonicity
#print axioms LtsCausality.S4CausalityTower.S4.s4_separates_all_Lm_from_HH

#print axioms LtsCausality.SkewesCollapse.leastFrom_spec
#print axioms LtsCausality.SkewesCollapse.offset_Li_collapses_skewes_to_2
#print axioms LtsCausality.SkewesCollapse.all_quarter_lnUpper_certified
#print axioms LtsCausality.SkewesCollapse.all_int_lnUpper_certified
#print axioms LtsCausality.SkewesCollapse.principal_li_exceeds_pi_all_2_to_200
#print axioms LtsCausality.SkewesCollapse.offset_Li_fails_at_2_and_3

#print axioms LtsCausality.SierpinskiVacuity.sierpinski_exponential_t1_forces_empty
#print axioms LtsCausality.SierpinskiVacuity.mo_263955_vacuity_collapse
#print axioms LtsCausality.SierpinskiVacuity.sierpinski_is_T0
#print axioms LtsCausality.SierpinskiVacuity.sierpinski_not_T1
#print axioms LtsCausality.SierpinskiVacuity.sierpinski_not_T2
#print axioms LtsCausality.SierpinskiVacuity.sierpinski_is_exponential_over_unit

#print axioms LtsCausality.LtsSoundnessMetatheory.live_lts_incentive_inverted
#print axioms LtsCausality.LtsSoundnessMetatheory.repaired_lts_incentive_aligned
#print axioms LtsCausality.LtsSoundnessMetatheory.tower2_5_exceeds_10_pow_19659
#print axioms LtsCausality.LtsSoundnessMetatheory.buggy_lint_accepts_dos_payload
#print axioms LtsCausality.LtsSoundnessMetatheory.safeEval_sound_and_bounded
#print axioms LtsCausality.LtsSoundnessMetatheory.safe_lint_rejects_dos_and_accepts_valid

#print axioms LtsCausality.NonVacuity.nonvac_dihedral_d5
#print axioms LtsCausality.NonVacuity.nonvac_sl23_nogo
#print axioms LtsCausality.NonVacuity.nonvac_s4_fourfold_branching
#print axioms LtsCausality.NonVacuity.nonvac_skewes_offset_collapse
#print axioms LtsCausality.NonVacuity.nonvac_sierpinski_repair
#print axioms LtsCausality.NonVacuity.nonvac_safe_eval

#print axioms LtsCausality.AdversarialTests.s4_not_central_by_metabelian
#print axioms LtsCausality.AdversarialTests.sl23_not_metabelian
#print axioms LtsCausality.AdversarialTests.fan_all_five_reported_counts_refuted
#print axioms LtsCausality.AdversarialTests.s4_separates_L0_L1_L2
#print axioms LtsCausality.AdversarialTests.safeEval_rejects_overflow
#print axioms LtsCausality.AdversarialTests.sierpinski_fails_T1_and_T2
