module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Solution

@[expose] public section

namespace Palomar

open Challenge Solution

theorem erratum1_mo107437_c4_and_phase_transition : Prop_Erratum1_MO107437_C4_And_PhaseTransition :=
  solve_erratum1_mo107437

theorem erratum2_mo298064_infinite_family_and_finite_counts : Prop_Erratum2_MO298064_InfiniteFamily_And_FiniteCounts :=
  solve_erratum2_mo298064

theorem erratum3_a357127_complete_resolution : Prop_Erratum3_A357127_CompleteResolution :=
  solve_erratum3_a357127

theorem erratum4_mo331165_nondegenerate_solenoidal : Prop_Erratum4_MO331165_NonDegenerateSolenoidal :=
  solve_erratum4_mo331165

theorem erratum5_mo217457_nondegenerate_insurance_det : Prop_Erratum5_MO217457_NonDegenerateInsuranceDet :=
  solve_erratum5_mo217457

theorem chainB_scott_purity_and_ame6 : Prop_ChainB_ScottPurity_And_AME6 :=
  solve_chainB_scott_ame6

theorem chainB_lean_lexer_soundness : Prop_ChainB_LeanLexerSoundness :=
  solve_chainB_lexer_soundness

end Palomar
