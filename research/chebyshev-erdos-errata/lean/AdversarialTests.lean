module

public import LtsChebyshevErdos

/-!
# Adversarial & Boundary Separation Test Suite (`AdversarialTests.lean`)

Proves explicitly that deliberately inverted, weakened, or boundary-violating claims
are formally refuted inside the Lean kernel.
-/

@[expose] public section

namespace LtsChebyshevErdos.AdversarialTests

open LtsChebyshevErdos.Erdos142
open LtsChebyshevErdos.EdenSeparation
open LtsChebyshevErdos.VerifierSoundness
open LtsChebyshevErdos.ChebyshevSignedGiuga

/-- Adversarial 1: `r 4 3 ≤ r 3 3` is refuted (`3 ≤ 2` impossible). -/
theorem adversarial_r4_le_r3_false : ¬ (r 4 3 ≤ r 3 3) := by decide

/-- Adversarial 2: `r 4 9 ≤ r 3 9` is refuted (`7 ≤ 5` impossible). -/
theorem adversarial_r4_le_r3_at_9_false : ¬ (r 4 9 ≤ r 3 9) := by decide

/-- Adversarial 3: `{0, 1, 2}` is NOT 3-AP-free. -/
theorem adversarial_full_3_not_3ap_free : ¬ IsAPFree 3 3 (fun x => x < 3) :=
  full_set_3_not_3APFree

/-- Adversarial 4: `105 = 3·5·7` satisfies bare `SignedGiuga` yet FAILS `StrongSignedGiuga`
    (`mse-2615963`) by Mod-3 Sign-Locking at `p = 7`. -/
theorem adversarial_105_fails_strong :
    ¬ ∃ G : StrongSignedGiuga, G.ps = [3, 5, 7] ∧ G.signs = [-1, 1, 1] :=
  strong_signed_giuga_105_refuted

/-- Adversarial 5: `58,476,705 = 3·5·7·103·5407` satisfies bare `SignedGiuga` yet FAILS
    `StrongSignedGiuga` (`mse-2615963`) by Mod-3 Sign-Locking at `p = 7`. -/
theorem adversarial_5prime_fails_strong :
    ¬ ∃ G : StrongSignedGiuga, G.ps = [3, 5, 7, 103, 5407] ∧ G.signs = [-1, 1, 1, -1, 1] :=
  five_prime_witness_killed_by_mod3_lock

/-- Adversarial 6: The Cantor comb is NOT topologically transitive and NOT sensitive. -/
theorem adversarial_cantor_comb_not_chaotic :
    ¬ IsTopologicallyTransitive (cantorCombSystem 3 5) CantorCombAttractor ∧
    ¬ IsSensitive (cantorCombSystem 3 5) CantorCombAttractor :=
  ⟨cantorComb_not_topologically_transitive 3 5, cantorComb_not_sensitive 3 5⟩

/-- Adversarial 7: Unpatched `tools/lint.py:630` fails on EVERY non-empty visibility modifier
    (`private`, `protected`, `local`, `scoped`, `partial`, `@[...]`). -/
theorem adversarial_unpatched_lint_fails_all_six_modifiers :
    unpatchedLintRejects ⟨.privateMod, .defKw, "aux"⟩ = false ∧
    unpatchedLintRejects ⟨.protectedMod, .abbrevKw, "aux"⟩ = false ∧
    unpatchedLintRejects ⟨.localMod, .instanceKw, "aux"⟩ = false ∧
    unpatchedLintRejects ⟨.scopedMod, .structureKw, "aux"⟩ = false ∧
    unpatchedLintRejects ⟨.partialMod, .defKw, "aux"⟩ = false ∧
    unpatchedLintRejects ⟨.attributeMod, .defKw, "aux"⟩ = false ∧
    patchedLintRejects ⟨.privateMod, .defKw, "aux"⟩ = true ∧
    patchedLintRejects ⟨.protectedMod, .abbrevKw, "aux"⟩ = true ∧
    patchedLintRejects ⟨.localMod, .instanceKw, "aux"⟩ = true ∧
    patchedLintRejects ⟨.scopedMod, .structureKw, "aux"⟩ = true ∧
    patchedLintRejects ⟨.partialMod, .defKw, "aux"⟩ = true ∧
    patchedLintRejects ⟨.attributeMod, .defKw, "aux"⟩ = true := by
  decide

/-- Adversarial 8: Unsound frontier `openNeeded` returns `0` on unproved open target,
    while `soundOpenNeeded` returns `some 1`. -/
theorem adversarial_frontier_bug :
    let t := ReductionTree.andNode [.leaf true, .leaf false]
    isClosed t = false ∧ buggyAndOpenNeeded [.leaf true, .leaf false] = 0 ∧ soundOpenNeeded t = some 1 :=
  frontier_buggy_openNeeded_zero_on_open_target

end LtsChebyshevErdos.AdversarialTests
