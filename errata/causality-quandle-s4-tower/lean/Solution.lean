/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
module

public import LtsCausality

/-! # Verified Solution Matching `Challenge.lean` Signatures (Zero `sorry`, Zero `Classical.choice`) -/

namespace LtsCausality.Challenge

open LtsCausality.GroupCore
open LtsCausality.AllenSwenbergClasp
open LtsCausality.S4CausalityTower
open LtsCausality.SkewesCollapse
open LtsCausality.SierpinskiVacuity
open LtsCausality.LtsSoundnessMetatheory

public theorem challenge_dihedral_nogo (n : Nat) (hn : 0 < n) (m : Nat) :
    letI := dihGrp hn
    (∀ h : HHColoring (Dih n), asmToHH (dih_central_by_metabelian n hn) (hhToASm m h) = h) ∧
    (∀ A : ASmColoring (Dih n) m, hhToASm m (asmToHH (dih_central_by_metabelian n hn) A) = A) :=
  fan_arxiv_2509_03544_dihedral_nogo n hn m

public theorem challenge_sl23_nogo (m : Nat) :
    (∀ h : HHColoring SL23, asmToHH SL23.sl23_central_by_metabelian (hhToASm m h) = h) ∧
    (∀ A : ASmColoring SL23 m, hhToASm m (asmToHH SL23.sl23_central_by_metabelian A) = A) :=
  SL23.sl23_causality_nogo m

public theorem challenge_s4_global_bijection (m : Nat) :
    (∀ B : S4.S4ASmBundle m, S4.s4ASmToBundle (S4.s4BundleToASm B) = B) ∧
    (∀ A : ASmColoring S4 m, S4.s4BundleToASm (S4.s4ASmToBundle A) = A) :=
  ⟨S4.s4ASm_left_inv m, S4.s4ASm_right_inv m⟩

public theorem challenge_s4_exponential_tower (m : Nat) :
    S4.s4ASmCount m = 744 + 288 * (16 ^ m) ∧
    S4.s4ASmCount m = 1032 + 288 * (16 ^ m - 1) :=
  S4.s4_exponential_tower_exact m

public theorem challenge_skewes_offset_collapse (L : Nat → Int) (h0 : 0 ≤ L 0) (h1 : 0 ≤ L 1) (h2 : L 2 = 0) :
    (∀ n : Nat, n < 2 → ¬ ((primePi n : Int) > L n)) ∧
    ((primePi 2 : Int) > L 2) ∧
    (∀ bound : Nat, 2 ≤ bound →
      leastFrom (fun n => decide ((primePi n : Int) > L n)) 0 (bound + 1) = some 2) :=
  offset_Li_collapses_skewes_to_2 L h0 h1 h2

public theorem challenge_mo_263955_vacuity {X Y : Type} {τX : TopSpace X} {τO : TopSpace (Opens τX)}
    (hT2 : IsT2 τO) (hexp : IsSierpinskiExponential τO) :
    (X → False) ∧ (∀ f g : X → Y, f = g) :=
  mo_263955_vacuity_collapse hT2 hexp

public theorem challenge_lint_eval_dos_and_safe_eval :
    10 ^ 19659 < tower2 5 ∧
    buggyLintAccepts dosPayload5 = true ∧
    safeLintAccepts dosPayload5 = false :=
  ⟨tower2_5_exceeds_10_pow_19659,
   buggy_lint_accepts_dos_payload.1,
   safe_lint_rejects_dos_and_accepts_valid.1⟩

end LtsCausality.Challenge
