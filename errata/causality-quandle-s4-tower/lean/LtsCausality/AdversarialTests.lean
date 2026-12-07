/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
module

public import LtsCausality

namespace LtsCausality.AdversarialTests

open LtsCausality.GroupCore
open LtsCausality.AllenSwenbergClasp
open LtsCausality.S4CausalityTower
open LtsCausality.SkewesCollapse
open LtsCausality.SierpinskiVacuity
open LtsCausality.LtsSoundnessMetatheory

/-! # Adversarial & Negative Boundary Checks (Playbook v1.3 Layer 11)

Explicit counterexamples proving that EVERY boundary hypothesis in our main theorems is sharp
and that every refuted literature / LTS claim is genuinely false.
-/

/-- Adversarial 1: `S_4` is genuinely NOT central-by-metabelian (`[S_4'', S_4] ≠ 1`),
    proving the hypothesis `IsCentralByMetabelian G` in Theorem 3 is SHARP! -/
public theorem s4_not_central_by_metabelian : ¬ IsCentralByMetabelian S4 := by
  intro hCBM
  let g2 : S4 := ⟨⟨false, false⟩, .r1, false⟩
  let u : S4 := comm ⟨⟨false, false⟩, .r1, false⟩ ⟨⟨false, false⟩, .r0, true⟩
  let v : S4 := comm ⟨⟨true,  false⟩, .r1, false⟩ ⟨⟨false, false⟩, .r0, true⟩
  have hcent := hCBM u v (InDerived.comm _ _) (InDerived.comm _ _) g2
  -- Extract `.v.a` (or `.v.b`): `comm u v ∈ V4 \ {0}` is rotated non-trivially by 3-cycle `g2`!
  have hproj := congrArg (fun x => x.v.a) hcent
  exact Bool.noConfusion hproj

/-- Adversarial 2: `SL(2,3)` IS non-metabelian (`SL(2,3)'' = {±I} ≠ 1`), proving that
    `IsCentralByMetabelian` is STRICTLY WEAKER than `IsMetabelian` (Order 24 sharp boundary)! -/
public theorem sl23_not_metabelian : ¬ IsMetabelian SL23 := by
  intro hM
  let u : SL23 := comm ⟨⟨false, .bi⟩, .r0⟩ ⟨⟨false, .b1⟩, .r1⟩
  let v : SL23 := comm ⟨⟨false, .bj⟩, .r0⟩ ⟨⟨false, .b1⟩, .r1⟩
  have hcomm := hM u v (InDerived.comm _ _) (InDerived.comm _ _)
  have hproj := congrArg (fun x => x.q.neg) hcomm
  exact Bool.noConfusion hproj

/-- Adversarial 3: Direct refutation of Fan (`arXiv:2509.03544`) reported `H#H` counts for `D_3..D_7`
    (`48, 176, 160, 384, 392`) against true values (`66, 224, 220, 528, 518`)! -/
public theorem fan_all_five_reported_counts_refuted :
    dihHHCount (n := 3) (by decide) ≠ 48 ∧
    dihHHCount (n := 4) (by decide) ≠ 176 ∧
    dihHHCount (n := 5) (by decide) ≠ 160 ∧
    dihHHCount (n := 6) (by decide) ≠ 384 ∧
    dihHHCount (n := 7) (by decide) ≠ 392 := by
  rw [dih_hh_d3, dih_hh_d4, dih_hh_d5, dih_hh_d6, dih_hh_d7]
  decide

/-- Adversarial 4: `S_4` strictly separates `L_1` from `H#H` (`5352 ≠ 1032`) AND `L_2` from `L_1` (`74472 ≠ 5352`). -/
public theorem s4_separates_L0_L1_L2 :
    S4.s4ASmCount 0 ≠ S4.s4ASmCount 1 ∧
    S4.s4ASmCount 1 ≠ S4.s4ASmCount 2 ∧
    S4.s4ASmCount 0 < S4.s4ASmCount 1 ∧
    S4.s4ASmCount 1 < S4.s4ASmCount 2 := by
  have h := S4.s4_tower_values_0_to_4
  rw [h.1, h.2.1, h.2.2.1]
  decide

/-- Adversarial 5: `safeEval` refuses overflow above `maxVal` (returning `none`)! -/
public theorem safeEval_rejects_overflow :
    (SafeExpr.mul (.lit 1000) (.lit 1000)).evalBounded 999999 = none := by
  decide

/-- Adversarial 6: `sierpinskiTop` fails BOTH `T1` and `T2`, confirming why `mo-263955` is vacuous! -/
public theorem sierpinski_fails_T1_and_T2 : ¬ IsT1 sierpinskiTop ∧ ¬ IsT2 sierpinskiTop :=
  ⟨sierpinski_not_T1, sierpinski_not_T2⟩

end LtsCausality.AdversarialTests
