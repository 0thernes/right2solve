-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
import PalomarSolution

/-!
# VerifyAxioms — Exhaustive Axiom Audit for `LtsSpectralAtlas` & `PalomarSolution`

Audits ALL 22 Palomar headline theorems, ALL 6 non-vacuity certificates, ALL 6 adversarial
sharpness certificates, plus 4 additional Link 3–5 headline theorems (= 38 declarations total).
Every declaration MUST stay strictly within `[]` or subset of `[propext, Quot.sound]`:
- ZERO `Classical.choice`
- ZERO `sorryAx`
- ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` / `_native`
-/

-- All 22 Palomar Solution Headline Targets
#print axioms LtsSpectralAtlas.Palomar.prove_l1a_lts_degenerate_witness
#print axioms LtsSpectralAtlas.Palomar.prove_l1b_zhang_universal_quadratic_pencil
#print axioms LtsSpectralAtlas.Palomar.prove_l1c_zhang_exact_hurwitz_boundary
#print axioms LtsSpectralAtlas.Palomar.prove_l1d_zhang_unit_circle_factorization
#print axioms LtsSpectralAtlas.Palomar.prove_l1e_zhang_unit_circle_sign_dichotomy
#print axioms LtsSpectralAtlas.Palomar.prove_l1f_zhang_undirected_real_spectrum_stable
#print axioms LtsSpectralAtlas.Palomar.prove_l1g_c4_nondegenerate_eigenvector_refutation
#print axioms LtsSpectralAtlas.Palomar.prove_l1h_c5_charpoly_and_hurwitz_obstruction
#print axioms LtsSpectralAtlas.Palomar.prove_l2a_psd_iff_eulerian
#print axioms LtsSpectralAtlas.Palomar.prove_l2b_strongly_connected_kernel_dim_one
#print axioms LtsSpectralAtlas.Palomar.prove_l2c_weakly_connected_no_zero_row_kernel_dim_two
#print axioms LtsSpectralAtlas.Palomar.prove_l3a_congruence_orbit_and_trace_shift
#print axioms LtsSpectralAtlas.Palomar.prove_l3b_char2_trace_bilinear_identity
#print axioms LtsSpectralAtlas.Palomar.prove_l3c_odd_dim_pair_factorization
#print axioms LtsSpectralAtlas.Palomar.prove_l3d_universal_sign_violations
#print axioms LtsSpectralAtlas.Palomar.prove_l3e_exhaustive_finite_field_certificates
#print axioms LtsSpectralAtlas.Palomar.prove_l4a_berger_divergence_iff_curl_free
#print axioms LtsSpectralAtlas.Palomar.prove_l4b_berger_infinite_nondegenerate_orthogonal_family
#print axioms LtsSpectralAtlas.Palomar.prove_l5a_nondegenerate_strict_refutation
#print axioms LtsSpectralAtlas.Palomar.prove_l5b_independent_bern_half_geometric_growth
#print axioms LtsSpectralAtlas.Palomar.prove_l6a_naive_strip_unsound_and_unbounded_spoofing
#print axioms LtsSpectralAtlas.Palomar.prove_l6b_complete_strip_idempotent

-- Additional Core Erratum & Structural Certificates
#print axioms LtsSpectralAtlas.Link2.mo237999_nondegenerate_irreducible_family
#print axioms LtsSpectralAtlas.Link3.mo298064_zero_sum_conservation
#print axioms LtsSpectralAtlas.Link4.mo331165_lts_constant_witness_degenerate
#print axioms LtsSpectralAtlas.Link5.mo217457_lts_degenerate_zero_claims_certificate

-- All 6 Non-Vacuity Certificates
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link1_zhang
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link2_eulerian_strongly_connected
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link3_sym_trace_bias
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link4_solenoidal
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link5_pmfs
#print axioms LtsSpectralAtlas.NonVacuity.nonvacuity_link6_lexer

-- All 6 Adversarial Sharpness Certificates
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link1_cycle_phase_transition_sharp
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link2_non_eulerian_breaks_psd
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link3_quadratic_character_sign_flip
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link4_nonzero_curl_breaks_berger
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link5_dependent_vs_independent_separation
#print axioms LtsSpectralAtlas.AdversarialTests.adv_link6_unterminated_delimiters_rejected
