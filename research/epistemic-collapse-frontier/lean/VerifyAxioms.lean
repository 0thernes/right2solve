import AllTargets

/-!
# Verbatim Axiom Audit (`VerifyAxioms.lean`)

Every headline theorem across all 5 links, `Solution`, `PalomarSolution`, `NonVacuity`, and
`AdversarialTests` must depend ONLY on `[]` or a strict subset of `[propext, Quot.sound]`,
with **ZERO `Classical.choice`**, **ZERO `sorryAx`**, and **ZERO `Lean.ofReduceBool`**.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

-- Link 1: Regularity-Asymmetry Loophole & Discrete Identifiability
#print axioms LtsEpistemic.Link1.lts_asymmetry_loophole_refutation
#print axioms LtsEpistemic.Link1.triangular_edge_global_identifiability
#print axioms LtsEpistemic.Link1.regular_interior_nonidentifiability_sharp

-- Link 2: Prime-Free Coquand-Lombardi Polynomial Dimension
#print axioms LtsEpistemic.Link2.cl_prop_irrelevance_erases_method
#print axioms LtsEpistemic.Link2.cl_dim_zero_iff_trivial
#print axioms LtsEpistemic.Link2.cl_dim_field_exact_zero
#print axioms LtsEpistemic.Link2.cl_poly_down_universal
#print axioms LtsEpistemic.Link2.cl_poly_field_dim_lt_two_constructive
#print axioms LtsEpistemic.Link2.cl_poly_field_exact_dim_one
#print axioms LtsEpistemic.Link2.f5_poly_exact_dim_one

-- Link 3: Exact Z[sqrt(2)] Komlos Discrepancy & All-Depths Kunisky Haar Tree
#print axioms LtsEpistemic.Link3.komlos_dim1_exact_upper
#print axioms LtsEpistemic.Link3.komlos_dim1_tight
#print axioms LtsEpistemic.Link3.haarCol_normSq_exact
#print axioms LtsEpistemic.Link3.haarCol_orthogonal
#print axioms LtsEpistemic.Link3.kunisky_haar_discrepancy_all_depths
#print axioms LtsEpistemic.Link3.kunisky_beats_two_at_depth_four
#print axioms LtsEpistemic.Link3.kunisky_exceeds_232_over_100_at_depth_eight

-- Link 4: Universal Refutation & Repaired Unique Peak of arXiv:2207.09757 (lem-conv2)
#print axioms LtsEpistemic.Link4.hypergeom_step_diff_exact
#print axioms LtsEpistemic.Link4.absL_strict_increase_before_peak
#print axioms LtsEpistemic.Link4.absL_strict_decrease_after_peak
#print axioms LtsEpistemic.Link4.lem_conv2_universal_refutation
#print axioms LtsEpistemic.Link4.lem_conv2_repaired_unique_global_peak
#print axioms LtsEpistemic.Link4.lem_conv2_concrete_n1_i4_exact

-- Link 5: Governance, Ledger Conservation & Lexer Soundness
#print axioms LtsEpistemic.Link5.lts_review_vote_single_objector_veto
#print axioms LtsEpistemic.Link5.lts_60_day_gate_and_trusted_bypass
#print axioms LtsEpistemic.Link5.lts_ledger_42934_exact_conservation
#print axioms LtsEpistemic.Link5.repaired_governance_soundness
#print axioms LtsEpistemic.Link5.lexer_char_literal_desync_703e2bea

-- Umbrella & Palomar Master Surface
#print axioms LtsEpistemic.Palomar.epistemic_collapse_master_theorem
#print axioms LtsEpistemic.NonVacuity.nonvac_link1_upper_triangular
#print axioms LtsEpistemic.NonVacuity.nonvac_link2_f5_polynomial_ring
#print axioms LtsEpistemic.NonVacuity.nonvac_link3_depth2_kunisky
#print axioms LtsEpistemic.NonVacuity.nonvac_link4_admissible_pairs
#print axioms LtsEpistemic.NonVacuity.nonvac_link5_escrow_mass
#print axioms LtsEpistemic.AdversarialTests.adv_link1_dirac_collision
#print axioms LtsEpistemic.AdversarialTests.adv_link2_trivial_ring_dim_lt_zero
#print axioms LtsEpistemic.AdversarialTests.adv_link4_multi_counterexamples
#print axioms LtsEpistemic.AdversarialTests.adv_link5_veto_vs_supermajority
