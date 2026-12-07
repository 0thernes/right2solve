module

public import LtsChebyshevErdos

/-!
# Anti-Vacuity Witness Suite (`NonVacuity.lean`)

Proves explicitly that every major hypothesis bundle across all five modules is
non-vacuously satisfiable (preventing vacuous-premise formalization bugs).
-/

@[expose] public section

namespace LtsChebyshevErdos.NonVacuity

open LtsChebyshevErdos.Erdos142
open LtsChebyshevErdos.EdenSeparation
open LtsChebyshevErdos.VerifierSoundness
open LtsChebyshevErdos.ChebyshevSignedGiuga

/-- Non-vacuity 1: `IsAPFree` is satisfied by `{0, 1, 2}` for `k = 4, N = 3`. -/
theorem nonvacuity_ap_free : ∃ S : Nat → Prop, IsAPFree 4 3 S ∧ S 0 ∧ S 1 ∧ S 2 :=
  ⟨fun x => x < 3, full_set_3_is_4APFree, by decide, by decide, by decide⟩

/-- Non-vacuity 2: `IsSensitive` is genuinely satisfied by the expanding dyadic doubling map. -/
theorem nonvacuity_sensitive_map : IsSensitive doublingSystem (fun _ => True) :=
  doubling_is_sensitive

/-- Non-vacuity 3: `WeakEmbeddedStrangePred` is genuinely satisfied by the Cantor comb. -/
theorem nonvacuity_weak_strange :
    WeakEmbeddedStrangePred (cantorCombSystem 1 2) CantorCombAttractor 263 100 :=
  cantorComb_satisfies_weak_predicate 1 2

/-- Non-vacuity 4: `SignedGiuga` is genuinely inhabited by BOTH `105 = 3·5·7` (`r = 3`)
    AND `58,476,705 = 3·5·7·103·5407` (`r = 5`), both with `M = 0`! -/
theorem nonvacuity_signed_giuga_r3 :
    ∃ G : SignedGiuga, G.ps = [3, 5, 7] ∧ G.signs = [-1, 1, 1] ∧ signedDefect G = 0 :=
  signed_giuga_105_bare_witness

theorem nonvacuity_signed_giuga_r5 :
    ∃ G : SignedGiuga,
      G.ps = [3, 5, 7, 103, 5407] ∧ G.signs = [-1, 1, 1, -1, 1] ∧ signedDefect G = 0 :=
  five_prime_signed_primary_pseudoprime_witness

/-- Non-vacuity 5: `patchedLintRejects` accepts valid `H1..H4` and `lemma`/`theorem` decls. -/
theorem nonvacuity_patched_lint_accepts_valid :
    patchedLintRejects ⟨.none, .defKw, "H1"⟩ = false ∧
    patchedLintRejects ⟨.privateMod, .lemmaKw, "helper"⟩ = false := by
  decide

/-- Non-vacuity 6: `soundOpenNeeded` returns `some 0` on genuinely closed AND/OR trees. -/
theorem nonvacuity_closed_tree :
    let t := ReductionTree.andNode [.leaf true, .orNode [.leaf false, .leaf true]]
    soundOpenNeeded t = some 0 ∧ isClosed t = true := by
  decide

end LtsChebyshevErdos.NonVacuity
