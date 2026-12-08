-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse

/-!
# Verbatim Axiom Audit for All Headline Theorems

Permitted axiom allowlist: `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`,
zero `_native`, zero custom axioms). Our constructive proofs require NO `Classical.choice`!
-/

#print axioms LTSErrataCollapse.E1.e1_phantom_predicate_vacuity
#print axioms LTSErrataCollapse.E1.e1_vacuous_on_empty_type
#print axioms LTSErrataCollapse.E1.e1_semantic_predicate_nonvacuous
#print axioms LTSErrataCollapse.E2.e2_universal_model_refutable
#print axioms LTSErrataCollapse.E2.e2_refutable_even_for_trivial_target
#print axioms LTSErrataCollapse.E3.indiscrete_bool_not_t2
#print axioms LTSErrataCollapse.E3.indiscrete_bool_contractible
#print axioms LTSErrataCollapse.E3.no_injective_addhom_z2_to_z
#print axioms LTSErrataCollapse.E3.e3_bost_indiscrete_degeneracy
#print axioms LTSErrataCollapse.E4.e4_p1_zero_unique
#print axioms LTSErrataCollapse.E4.e4_manin_n1_degenerate_boundary
#print axioms LTSErrataCollapse.E4.e4_repaired_n_ge_2_infinite_points
#print axioms LTSErrataCollapse.E5.e5_buggy_polygon_impossible
#print axioms LTSErrataCollapse.E5.e5_holyhedron_precedence_and_repair
#print axioms LTSErrataCollapse.E6.e6_universal_shadowing_collapse
#print axioms LTSErrataCollapse.E6.e6_lean4_letI_shadowing_demo
#print axioms LTSErrataCollapse.E6.e6_phiLTS_not_order_invariant
#print axioms LTSErrataCollapse.E6.e6_phiLTS_not_unordered_definable
#print axioms LTSErrataCollapse.IntLinAlg.exists_nonzero_int_kernel
#print axioms LTSErrataCollapse.E8.e8_empty_subset_vacuous_zero_pivots
#print axioms LTSErrataCollapse.E8.e8_singleton_vacuous_zero_pivots
#print axioms LTSErrataCollapse.E8.e8_open_halfline_one_pivot_injective
#print axioms LTSErrataCollapse.E8.e8_global_1d_one_pivot_fails
#print axioms LTSErrataCollapse.E8.e8_global_nd_n_plus_one_pivots_injective
#print axioms LTSErrataCollapse.E8.e8_global_nd_le_n_pivots_fail
#print axioms LTSErrataCollapse.E8.e8_exact_global_triangulation_iff
#print axioms LTSErrataCollapse.E8.e8_dim0_zero_pivots_injective
#print axioms LTSErrataCollapse.E8.e8_pivot_triangulation_erratum_and_repair
#print axioms LTSErrataCollapse.EF.ef_formula_sound
#print axioms LTSErrataCollapse.EF.ef_sentence_threshold_invariant
#print axioms LTSErrataCollapse.Collapse.order_invariant_collapse_tw0
#print axioms LTSErrataCollapse.Collapse.order_invariant_collapse_tw0_exists
#print axioms LTSErrataCollapse.Collapse.hasOrderPair_isOrderInvariant
#print axioms LTSErrataCollapse.Collapse.hasOrderPair_compiled_separates_1_2
#print axioms LTSErrataCollapse.Sharpness.hasAtLeastPow2Sub1_qrank
#print axioms LTSErrataCollapse.Sharpness.hasAtLeastPow2Sub1_eval
#print axioms LTSErrataCollapse.Sharpness.ef_threshold_sharp
