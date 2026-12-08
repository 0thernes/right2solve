-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LtsWave7.BernsteinRigidity
public import LtsWave7.GrothendieckCoverErratum
public import LtsWave7.PrimeSubstitutionErratum

/-!
# Adversarial & Negative Boundary Tests (`LtsWave7.AdversarialTests`)
-/

namespace LtsWave7.AdversarialTests

open LtsWave7.BernsteinRigidity
open LtsWave7.GrothendieckCoverErratum
open LtsWave7.PrimeSubstitutionErratum

/-- Adversarial 1: A non-uniform full-support measure `(2, 1, 1, 1)` on `Fin 4`
    FAILS Bernstein pairwise independence (showing rigidity is sharp). -/
public def skewed4 : Prob4 where
  D := 5
  hD := by decide
  w0 := 2
  w1 := 1
  w2 := 1
  w3 := 1
  sum_eq := rfl

public theorem skewed4_fails_bernstein : ¬ BernsteinPairwise skewed4 := by
  intro hB
  have hU := bernstein_fin4_full_support_unique_uniform skewed4 hB ⟨by decide, by decide, by decide, by decide⟩
  have h4 : 4 * skewed4.w0 = skewed4.D := hU.2.2.2
  simp [skewed4] at h4

/-- Adversarial 2: On `Fin 4`, Dirac corner `δ_0` satisfies Bernstein independence
    yet FAILS `FullSupport4` (proving full support is strictly necessary). -/
public theorem dirac0_bernstein_but_not_full_support :
    BernsteinPairwise (dirac4 4 (by decide) 0) ∧ ¬ FullSupport4 (dirac4 4 (by decide) 0) := by
  refine ⟨⟨dirac_satisfies_every_independence_pair 4 (by decide) 0 evA evB,
           dirac_satisfies_every_independence_pair 4 (by decide) 0 evA evC,
           dirac_satisfies_every_independence_pair 4 (by decide) 0 evB evC⟩, ?_⟩
  intro hF
  have h1 : 0 < (dirac4 4 (by decide) 0).w1 := hF.2.1
  simp [dirac4] at h1

/-- Adversarial 3: A non-uniform bit marginal `(D = 3, a_i = 1, a_j = 1)` fails `PairParityIndep`. -/
public theorem nonhalf_marginal_fails_pair_parity : ¬ PairParityIndep 3 1 1 := by
  intro h
  have h2 := pair_parity_indep_forces_half 3 1 1 (by decide) (by decide) (by decide) h
  omega

/-- Adversarial 4: Constant sequence has zero variance (contrasted with `primePi` strictly positive variance). -/
public theorem const_seq_zero_variance : scaledVariance (fun _ => 5) 20 = 0 := rfl

end LtsWave7.AdversarialTests
