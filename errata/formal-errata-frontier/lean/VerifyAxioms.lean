-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import LTSFormalErrata
import Solution
import PalomarSolution

/-!
# Comprehensive Axiom Audit (`VerifyAxioms.lean`)

Prints exact kernel axiom dependencies for all 52 exported theorems across Links 1–7,
`NonVacuity`, `AdversarialTests`, `Solution`, and `PalomarSolution`.
Every audited theorem must use strictly ZERO `Classical.choice`, ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, and ZERO custom axioms (`[]` or subset of `[propext, Quot.sound]`).
-/

-- Link 1: Order-Invariant FO Collapse at Treewidth 0 (E1)
#print axioms LTSFormalErrata.OrderInvariantRepair.shadowed_semantics_every_sentence_invariant
#print axioms LTSFormalErrata.OrderInvariantRepair.shadowed_phi_false_disproof_fin2
#print axioms LTSFormalErrata.OrderInvariantRepair.repaired_lts_phi_not_order_invariant
#print axioms LTSFormalErrata.OrderInvariantRepair.evalOrd_eq_canonModel
#print axioms LTSFormalErrata.OrderInvariantRepair.evalOrd_eq_of_blockEF
#print axioms LTSFormalErrata.OrderInvariantRepair.evalOrd_canon_eq_capped
#print axioms LTSFormalErrata.OrderInvariantRepair.order_invariant_fo_collapse_tw0

-- Link 2: Curry-Howard Polarity Collapse & Cyclotomic Identities (E2, E3)
#print axioms LTSFormalErrata.PolarityCollapse.lts_hilbert12_positive_collapse
#print axioms LTSFormalErrata.PolarityCollapse.lts_hilbert12_unsound_against_false_semantics
#print axioms LTSFormalErrata.PolarityCollapse.lts_final_state_negative_collapse
#print axioms LTSFormalErrata.PolarityCollapse.lts_final_state_refutes_even_with_unitary_model
#print axioms LTSFormalErrata.PolarityCollapse.curry_howard_polarity_duality
#print axioms LTSFormalErrata.PolarityCollapse.guarded_spec_non_degenerate
#print axioms LTSFormalErrata.PolarityCollapse.repaired_unitary_unique_final_state
#print axioms LTSFormalErrata.PolarityCollapse.cyclotomic_geom_factorization
#print axioms LTSFormalErrata.PolarityCollapse.cyclotomic_eval_n12

-- Link 3: Manin Conjecture Degeneracy & P^1 subset P^2 Repair (E4)
#print axioms LTSFormalErrata.ManinRepair.lts_manin_n1_singleton
#print axioms LTSFormalErrata.ManinRepair.lts_manin_n1_violates_linear_growth
#print axioms LTSFormalErrata.ManinRepair.coprimeGrid_eq_two_totientSum_sub_one
#print axioms LTSFormalErrata.ManinRepair.p1Count_eq_four_totientSum
#print axioms LTSFormalErrata.ManinRepair.dirichlet_coprime_partition
#print axioms LTSFormalErrata.ManinRepair.div_sq_le_sub_div
#print axioms LTSFormalErrata.ManinRepair.four_mul_coprimeGrid_ge_sq
#print axioms LTSFormalErrata.ManinRepair.manin_p1_linear_growth_bounds

-- Link 4: Bost Conjecture Separation & Finite T1 Discreteness (E5)
#print axioms LTSFormalErrata.BostTopologyRepair.indiscrete_two_contractible
#print axioms LTSFormalErrata.BostTopologyRepair.indiscrete_two_connected
#print axioms LTSFormalErrata.BostTopologyRepair.indiscrete_two_not_t0
#print axioms LTSFormalErrata.BostTopologyRepair.indiscrete_two_not_hausdorff
#print axioms LTSFormalErrata.BostTopologyRepair.finite_t1_singleton_open
#print axioms LTSFormalErrata.BostTopologyRepair.finite_t1_implies_discrete
#print axioms LTSFormalErrata.BostTopologyRepair.finite_t1_implies_hausdorff
#print axioms LTSFormalErrata.BostTopologyRepair.finite_t1_connected_card_le_one

-- Link 5: Holyhedron Operator-Precedence Vacuity & Punctured Face Witness (E6)
#print axioms LTSFormalErrata.HolyhedronRepair.buggy_guard_admits_wraparound
#print axioms LTSFormalErrata.HolyhedronRepair.repaired_guard_excludes_wraparound
#print axioms LTSFormalErrata.HolyhedronRepair.lts_holyhedron_buggy_vacuous
#print axioms LTSFormalErrata.HolyhedronRepair.repaired_punctured_face_exists

-- Link 6: Reduction-Lint & Placeholder Guard Soundness (E7, E8)
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.lts_lint_bypassed_by_inline_mp
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.repaired_lint_rejects_all_inline_mp
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.repaired_lint_rejects_disguised_inline_mp
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.repaired_lint_admits_genuine_reduction
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.mp_reduction_zero_deductive_gain
#print axioms LTSFormalErrata.LintAndPlaceholderSoundness.guarded_placeholder_pins_unique_value

-- Link 7: Zero-Mathlib Quantum SIC-POVM & Purity Floor Bridge (E9)
#print axioms LTSFormalErrata.QuantumAuditBridge.qubit_sic_unit_norm
#print axioms LTSFormalErrata.QuantumAuditBridge.qubit_sic_equiangular
#print axioms LTSFormalErrata.QuantumAuditBridge.qubit_sic_completeness
#print axioms LTSFormalErrata.QuantumAuditBridge.hesse_sic_norm
#print axioms LTSFormalErrata.QuantumAuditBridge.hesse_sic_equiangular
#print axioms LTSFormalErrata.QuantumAuditBridge.hesse_sic_completeness
#print axioms LTSFormalErrata.QuantumAuditBridge.cauchy_schwarz_purity_floor
#print axioms LTSFormalErrata.QuantumAuditBridge.bell_reduced_purity_saturates_floor

-- Link 8: Lean 4 Syntax & Static-Hazard Semantic Soundness
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.nat_sub_truncation_collapse
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.nat_sub_vacuous_bound
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.nat_sub_concrete_witness
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.int_sub_order_reflecting
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.nat_sub_loses_strict_negativity
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.nat_div_zero_collapse
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.unguarded_div_zero_refuted
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.guarded_div_eq_zero_iff
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.arrow_iff_precedence_divergence
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.arrow_iff_bool_equiv_iff
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.arrow_iff_exact_divergence_witnesses
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.listSup_empty_vacuous
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.le_listSup_of_mem
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.listSup_attained_of_nonempty
#print axioms LTSFormalErrata.LeanSyntaxHazardsRepair.link8_syntax_hazards_soundness

-- Link 9: Diophantine & Number-Theoretic Frontier Generalizations (MO-387042, MSE-2359790, Zelinsky)
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sun_two_param_identity
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sunK_ge_three
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sunK_strict_mono
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.lt_sunK
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sun_exponential_infinite_family
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sun_exponential_unbounded_solutions
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.sun_family_concrete_milestones
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.mse2359790_primorial_obstruction
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.zelinsky_refactorable_divisibility_step
#print axioms LTSFormalErrata.DiophantineAndArithmeticFrontier.link9_diophantine_and_arithmetic_frontier

-- Non-Vacuity & Adversarial Tests
#print axioms LTSFormalErrata.NonVacuity.link1_concrete_collapse_witness
#print axioms LTSFormalErrata.NonVacuity.discrete_one_t1_connected
#print axioms LTSFormalErrata.AdversarialTests.adv_e1_order_flip
#print axioms LTSFormalErrata.AdversarialTests.adv_e3_constant_map_not_unitary
#print axioms LTSFormalErrata.AdversarialTests.adv_e5_t1_fin2_not_connected
#print axioms LTSFormalErrata.AdversarialTests.adv_e6_wraparound_cases
#print axioms LTSFormalErrata.AdversarialTests.adv_e7_oceanswave_caught

-- Palomar Comparator Flagship Bundle
#print axioms Palomar.main_e1_order_invariant_collapse_tw0
#print axioms Palomar.main_e2_e3_polarity_duality_and_cyclotomic
#print axioms Palomar.main_e4_manin_repair_and_bounds
#print axioms Palomar.main_e5_bost_topology_repair
#print axioms Palomar.main_e6_holyhedron_repair
#print axioms Palomar.main_e7_e8_lint_and_placeholder_soundness
#print axioms Palomar.main_e9_quantum_sic_and_purity
#print axioms Palomar.main_link8_syntax_hazards
#print axioms Palomar.main_link9_diophantine_frontier
