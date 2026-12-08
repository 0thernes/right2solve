-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PalomarSolution

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Prints the exact transitive axiom dependencies of every flagship `Palomar.*` theorem.
All outputs must lie strictly within Lean's standard logical kernel
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Palomar.main_digraph_spectral_dichotomy
#print axioms Palomar.main_nondegenerate_insurance_refutation
#print axioms Palomar.main_finite_field_trace_rank_universal
#print axioms Palomar.main_solenoidal_current_pde
#print axioms Palomar.main_mod3_vacuity_ring_and_euler1747
#print axioms Palomar.main_trinomial_apery_all_primes
#print axioms Palomar.main_fixed_cutoff_and_verifier_soundness
#print axioms Palomar.main_nonvacuity_and_adversarial_sharpness
#print axioms Palomar.main_bouras_a357127_universal
#print axioms Palomar.main_live_census_2026_12_07
#print axioms Palomar.main_ordowski_a298076_universal
#print axioms Palomar.main_grand_conjecture_vacuity_collapses
