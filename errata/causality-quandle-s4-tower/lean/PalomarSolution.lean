/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
module

public import LtsCausality.GroupCore
public import LtsCausality.AllenSwenbergClasp
public import LtsCausality.S4CausalityTower

/-! # Palomar Module-System Verified Solution (Zero `sorry`, Zero `Classical.choice`) -/

namespace LtsCausality.Palomar

open LtsCausality.GroupCore
open LtsCausality.AllenSwenbergClasp
open LtsCausality.S4CausalityTower

public theorem palomar_central_by_metabelian_nogo
    {G : Type} [Grp G] (hG : IsCentralByMetabelian G) (m : Nat) :
    (∀ h : HHColoring G, asmToHH hG (hhToASm m h) = h) ∧
    (∀ A : ASmColoring G m, hhToASm m (asmToHH hG A) = A) :=
  ⟨central_by_metabelian_left_inv hG m, central_by_metabelian_right_inv hG m⟩

public theorem palomar_s4_causality_tower (m : Nat) :
    S4.s4ASmCount m = 744 + 288 * (16 ^ m) ∧
    (∀ m1 m2 : Nat, m1 < m2 → S4.s4ASmCount m1 < S4.s4ASmCount m2) :=
  ⟨(S4.s4_exponential_tower_exact m).1, fun _ _ h => S4.s4_strict_monotonicity h⟩

end LtsCausality.Palomar
