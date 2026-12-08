-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LtsWave7.BernsteinRigidity
public import LtsWave7.GrothendieckCoverErratum
public import LtsWave7.PrimeSubstitutionErratum

/-!
# Non-Vacuity Witnesses (`LtsWave7.NonVacuity`)
-/

namespace LtsWave7.NonVacuity

open LtsWave7.BernsteinRigidity
open LtsWave7.GrothendieckCoverErratum
open LtsWave7.PrimeSubstitutionErratum

/-- Witness 1: `unif4` is a genuine full-support Bernstein-independent measure on `Fin 4`. -/
public theorem nonvac_unif4_bernstein :
    BernsteinPairwise unif4 ∧ FullSupport4 unif4 :=
  unif4_bernstein_and_full_support

/-- Witness 2: 3D hypercube `(k = 3, D = 2, a = (1,1,1))` satisfies all pair-parity hypotheses. -/
public theorem nonvac_hypercube_k3 :
    (∀ i : Fin 3, 0 < (fun _ : Fin 3 => 1) i) ∧
    (∀ i : Fin 3, (fun _ : Fin 3 => 1) i < 2) ∧
    (∀ i j : Fin 3, i ≠ j → PairParityIndep 2 1 1) := by
  refine ⟨fun _ => Nat.zero_lt_one, fun _ => Nat.lt_succ_self 1, fun _ _ _ => ?_⟩
  unfold PairParityIndep
  rfl

/-- Witness 3: `robertsBoolCover` is non-empty and jointly surjective onto `Bool`. -/
public theorem nonvac_roberts_cover : JointlySurjective robertsBoolCover :=
  robertsBoolCover_surjective

/-- Witness 4: `mo-355437` holds identically for constant-zero dummy `X := fun _ => 0`. -/
public theorem nonvac_mo355437_zero_dummy :
    (1 : Int) * (1 - 2) < 0 ∧ 0 ≤ sumSqDev (fun _ => 0) 0 10 :=
  mo355437_decoupled_from_primes (fun _ => 0) 0 10 1 2 (by decide) (by decide)

end LtsWave7.NonVacuity
