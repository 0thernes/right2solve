module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import FormalErrataSentinel.Definitions

/-!
# Palomar Challenge Specification (`Challenge.lean`)

Excluded from `defaultTargets` in `lakefile.toml`; imports ONLY
`FormalErrataSentinel.Definitions` (zero proofs, zero `sorry`) and declares the six
headline theorem obligations discharged by `Solution.lean` for independent
comparator verification (`comparator.json`, permitted axioms `["propext", "Quot.sound"]`).
-/

namespace FormalErrataSentinel.Palomar

@[expose] public section

open FormalErrataSentinel

theorem p01_lexer_desync_and_fixed_soundness :
    (∀ payload : List Char, IsPlainCode payload →
      ltsStripComments (wrapDesync payload) = (ltsDesyncOut, true)) ∧
    (∀ payload : List Char, IsPlainCode payload →
      fixedStripComments (wrapDesync payload) =
        (fixedDesyncOutPrefix ++ payload ++ ['\n', '\n'], true)) := by
  sorry

theorem p02_prop_field_and_functor_vacuity :
    (∀ (α : Type) (P : Prop), P →
      ∃ g : AnalyticGeneratorStub α,
        g.isAnalyticOnDomain ∧ g.specialValuesGenerateAllAbelianExtensions) ∧
    (∀ (State : Type) (IsFinal : State → Prop),
      ¬ (∀ (m : PhysicalModelStub State) (d : m.Data),
          m.isGeneric d ∧ m.isAsymptoticallyFlat d ∧ m.isVacuum d →
          ∃ s : State, m.evolvesTo d s ∧ IsFinal s)) ∧
    (¬ (∀ (F : FunctorStub) (X : Type),
        ∀ x y : F.obj X,
          F.map (fun _ : X => PUnit.unit) x = F.map (fun _ : X => PUnit.unit) y → x = y)) := by
  sorry

theorem p03_mo107437_cycle_hurwitz_and_open_lhp :
    (∀ c den : Int, 0 < den →
      (0 < cycleHurwitzNum c den ↔ 0 < c) ∧
      (cycleHurwitzNum c den = 0 ↔ c = 0) ∧
      (cycleHurwitzNum c den < 0 ↔ c < 0)) ∧
    (∀ k : Nat, 2 ≤ k → cycleUnstableCount k = 2 * ((k - 1) / 4)) ∧
    (∀ r : Fin 8,
      let mv := matVecGauss (blockM (cycleAdj 4)) c4EigenVec r
      let iv := c4EigenVec r
      mv.re = -iv.im ∧ mv.im = iv.re) ∧
    (∀ a b rn sn q : Int, IsC6QuarticFactorization a b rn sn q → a < 0 ∨ b < 0) := by
  sorry

theorem p04_mo298064_all_primes_3_mod_4_and_dichotomy :
    (∀ p : Nat, IsPrimeNat p → p % 4 = 3 → ∀ t : Nat, (t * t + 1) % p ≠ 0) ∧
    (∀ p a : Nat, IsPrimeNat p → p % 4 = 3 → 0 < a → a < p →
      sym2Count p 1 0 < sym2Count p 1 a) := by
  sorry

theorem p05_nondegenerate_errata_resolvers :
    (mo217457Det64 1 2 < mo217457Det64 1 1 ∧ mo217457Det64 2 0 < mo217457Det64 2 1) ∧
    (∀ x y z p q : Int, 0 < q →
      let g := bergerGradRho x y z
      let rv := bergerRhoTimesV
      ¬ (q * rv.1 = p * g.1 ∧ q * rv.2.1 = p * g.2.1 ∧ q * rv.2.2 = p * g.2.2)) ∧
    (∀ n : Nat, 2 ≤ n → (n - 1) + 1 % n = n ∧ ((n - 1) + 1) % n = 0) := by
  sorry

theorem p06_lts_2026_12_06_ledger_conservation :
    ltsTotalSolved = 42934 ∧
    ltsTotalPoints = 1202593 ∧
    (ltsTotalPoints - ltsPtsOpen) * 1000 > 883 * ltsTotalPoints ∧
    (ltsPlaceholdersTotal - ltsPlaceholdersGuarded) = 226 ∧
    ltsWpPendingDefective = 5 ∧
    ltsWpPendingDefectivePts = 594 := by
  sorry

end

end FormalErrataSentinel.Palomar
