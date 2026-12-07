module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

@[expose] public section

namespace Solution

open Challenge
open LTSAudit
open LTSAudit.CycleBlockSpectrum
open LTSAudit.SymMatrixTraceRank
open LTSAudit.A357127Complete
open LTSAudit.SolenoidalCurrentPDE
open LTSAudit.InsuranceRecurrenceDet
open LTSAudit.ScottPurityAndAME6
open LTSAudit.LeanLexerSoundness

theorem solve_erratum1_mo107437 : Prop_Erratum1_MO107437_C4_And_PhaseTransition :=
  ⟨cycleAdj_zero_one 4 (by omega),
   cycleAdj_loop_free 4 (by omega),
   cycleAdj_strongly_connected 4 (by omega),
   c4Eigenvector_nonzero,
   c4_exact_imag_eigenvector,
   fun C S D x1 y1 x2 y2 hD hu hnt hsr hsi hpr hpi =>
     cycle_spectral_phase_transition C S D x1 y1 x2 y2 hD hu hnt hsr hsi hpr hpi⟩

theorem solve_erratum2_mo298064 : Prop_Erratum2_MO298064_InfiniteFamily_And_FiniteCounts :=
  ⟨fun p hp hp3 a ha => mo298064_infinite_family_p_mod4_eq3 p hp hp3 a ha,
   finite_nondegenerate_counterexamples⟩

theorem solve_erratum3_a357127 : Prop_Erratum3_A357127_CompleteResolution :=
  ⟨fun n p hn ha => bouras_conjecture1_universal n p hn ha,
   fun n m p r hn hnm han ham hr =>
     ⟨a357127_sum_identity n m p hn hnm han ham,
      a357127_exact_gcd_obstruction n m p r hn hnm han ham hr⟩,
   ⟨a357127_nondegenerate_refutation_35_61.1,
    a357127_nondegenerate_refutation_35_61.2.1,
    a357127_nondegenerate_refutation_35_61.2.2.2.1,
    a357127_nondegenerate_refutation_35_61.2.2.2.2⟩⟩

theorem solve_erratum4_mo331165 : Prop_Erratum4_MO331165_NonDegenerateSolenoidal :=
  ⟨witness_solenoidal_all_B,
   fun E y z hE =>
     ⟨(witness_rho_and_grad_strictly_pos E y z hE).1,
      (witness_rho_and_grad_strictly_pos E y z hE).2.1,
      (witness_not_parallel_anywhere E y z hE).2⟩⟩

theorem solve_erratum5_mo217457 : Prop_Erratum5_MO217457_NonDegenerateInsuranceDet :=
  ⟨witness_pmf_nondegenerate.2.2.1,
   witness_pmf_nondegenerate.2.2.2.1,
   witness_pmf_nondegenerate.2.2.2.2.1,
   witness_pmf_nondegenerate.2.2.2.2.2,
   mo217457_nondegenerate_refutation.2.1,
   mo217457_nondegenerate_refutation.2.2.1,
   mo217457_nondegenerate_refutation.2.2.2.2.2.1,
   mo217457_nondegenerate_refutation.2.2.2.2.2.2.1,
   mo217457_nondegenerate_refutation.2.2.2.2.2.2.2.2.2.1,
   mo217457_nondegenerate_refutation.2.2.2.2.2.2.2.2.2.2⟩

theorem solve_chainB_scott_ame6 : Prop_ChainB_ScottPurity_And_AME6 :=
  ⟨fun _ hN ρ hdiag => scott_purity_bound_and_equality hN ρ hdiag,
   ⟨all20Cuts_length,
    w5_all_20_balanced_cuts_perfect,
    w5_scott_purity_exact_all_20_cuts.1,
    w5_all_693_low_weight_paulis_vanish⟩⟩

theorem solve_chainB_lexer_soundness : Prop_ChainB_LeanLexerSoundness :=
  ⟨naive_lexer_desync_witness,
   fun c cmt rest h1 h2 h3 hnl =>
     charAware_immune_to_char_comment_desync c cmt rest h1 h2 h3 hnl⟩

end Solution
