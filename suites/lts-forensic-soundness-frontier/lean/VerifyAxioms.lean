-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
  VerifyAxioms.lean — Automated Axiom Audit for ALL Headline Theorems.

  Every audited theorem MUST use ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
  ZERO `Lean.trustCompiler`, ZERO custom axioms, AND ZERO `Classical.choice`
  (strictly empty `[]` or subset of `[propext, Quot.sound]`).

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  License: Apache-2.0
-/

import LtsFrontier
import Solution
import PalomarSolution

-- Part I.A: Soundness Metatheory
#print axioms LtsFrontier.SoundnessMetatheory.prefix_truncation_equates_contradictions
#print axioms LtsFrontier.SoundnessMetatheory.prefix_truncation_collapses_dag
#print axioms LtsFrontier.SoundnessMetatheory.unqualified_name_capture_unsound
#print axioms LtsFrontier.SoundnessMetatheory.oeis_a217494_ne_a217500
#print axioms LtsFrontier.SoundnessMetatheory.qualified_name_matching_sound
#print axioms LtsFrontier.SoundnessMetatheory.disjunctive_disproof_from_right_branch
#print axioms LtsFrontier.SoundnessMetatheory.disjunctive_disproof_leaves_headline_true
#print axioms LtsFrontier.SoundnessMetatheory.autoImplicit_flips_truth_value
#print axioms LtsFrontier.SoundnessMetatheory.four_soundness_obstructions_unified

-- Part I.B: Mo474314 Connectivity Refutation (Zenodo 10.5281/zenodo.24770135)
#print axioms LtsFrontier.Mo474314Refutation.graphR_regular_7
#print axioms LtsFrontier.Mo474314Refutation.graphR_edge_count
#print axioms LtsFrontier.Mo474314Refutation.graphR_four_colorable
#print axioms LtsFrontier.Mo474314Refutation.graphR_not_three_colorable
#print axioms LtsFrontier.Mo474314Refutation.graphR_seven_connected
#print axioms LtsFrontier.Mo474314Refutation.graphR_not_eight_connected
#print axioms LtsFrontier.Mo474314Refutation.graphG_min_degree_ge_7
#print axioms LtsFrontier.Mo474314Refutation.graphG_edge_count
#print axioms LtsFrontier.Mo474314Refutation.graphG_has_K6
#print axioms LtsFrontier.Mo474314Refutation.graphG_not_five_colorable
#print axioms LtsFrontier.Mo474314Refutation.graphG_cut3_separates_inl6_inr6
#print axioms LtsFrontier.Mo474314Refutation.graphG_not_four_connected
#print axioms LtsFrontier.Mo474314Refutation.graphG_not_seven_connected
#print axioms LtsFrontier.Mo474314Refutation.graphG_three_connected
#print axioms LtsFrontier.Mo474314Refutation.mo474314_complete_connectivity_refutation

-- Part II.A: Exact Kaprekar Core Operator
#print axioms LtsFrontier.KaprekarCore.adjRS_global_laws
#print axioms LtsFrontier.KaprekarCore.isBalancedRS_iff
#print axioms LtsFrontier.KaprekarCore.kapStep_balancedHist
#print axioms LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_495
#print axioms LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_6174
#print axioms LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_5digit_4cycles
#print axioms LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_8digit_3cycle

-- Part II.B: Homogeneous Kaprekar Lyapunov & Unbounded-Period Dichotomy
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_mass_conserved
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_u_monotone
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_regular_cone
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_regular_cone_order3
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_second_lyapunov
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_period2_family
#print axioms LtsFrontier.KaprekarHomogeneous.homogStep_periodic_on_u_le_v4_period_2_or_3

-- Part II.C: OEIS A164736, OEIS A164735, Infinite 7-Cycles & 4-Cycles
#print axioms LtsFrontier.KaprekarCycles.kapStep_shift_eNZ_e36
#print axioms LtsFrontier.KaprekarCycles.kapStep_shift_e36
#print axioms LtsFrontier.KaprekarCycles.fiveFam_exact_period5
#print axioms LtsFrontier.KaprekarCycles.fiveFam_complete_orbit_disjointness
#print axioms LtsFrontier.KaprekarCycles.F5_gf_identity
#print axioms LtsFrontier.KaprekarCycles.F5_reduced_gf_identity
#print axioms LtsFrontier.KaprekarCycles.F5_chai_wah_wu_order9_recurrence
#print axioms LtsFrontier.KaprekarCycles.F5_initial_values_match_A164736
#print axioms LtsFrontier.KaprekarCycles.unbal3_exact_period3
#print axioms LtsFrontier.KaprekarCycles.unbal3_orbit_disjoint
#print axioms LtsFrontier.KaprekarCycles.bal3Canon_exact_period3
#print axioms LtsFrontier.KaprekarCycles.bal3_exists_unique_canon
#print axioms LtsFrontier.KaprekarCycles.bal3Canon_orbit_disjoint
#print axioms LtsFrontier.KaprekarCycles.F3_kauers_koutschan_gf_identity
#print axioms LtsFrontier.KaprekarCycles.F3_chai_wah_wu_order23_recurrence
#print axioms LtsFrontier.KaprekarCycles.F3_initial_values_match_A164735
#print axioms LtsFrontier.KaprekarCycles.sevenFam_exact_period7
#print axioms LtsFrontier.KaprekarCycles.fiveDigit_fourCycles_exact

-- Part III: Solution & Palomar Solution Targets
#print axioms LtsFrontier.Solution.challenge_soundness_obstructions
#print axioms LtsFrontier.Solution.challenge_mo474314_refutation
#print axioms LtsFrontier.Solution.challenge_homogeneous_period_dichotomy
#print axioms LtsFrontier.Solution.challenge_oeis_a164736_five_cycles
#print axioms LtsFrontier.Solution.challenge_oeis_a164735_three_cycles
#print axioms LtsFrontier.Solution.challenge_seven_and_four_cycles
#print axioms Palomar.palomar_1_four_soundness_obstructions
#print axioms Palomar.palomar_2_mo474314_exact_connectivity_collapse
#print axioms Palomar.palomar_3_homogeneous_kaprekar_unbounded_period_dichotomy
#print axioms Palomar.palomar_4_oeis_a164736_six_families_and_order9_recurrence
#print axioms Palomar.palomar_5_oeis_a164735_three_cycles_and_degree23_gf
#print axioms Palomar.palomar_6_infinite_seven_cycle_family
