module

public import LtsChebyshevErdos.Erdos142Refutation
public import LtsChebyshevErdos.EdenStrangeSeparation
public import LtsChebyshevErdos.VerifierSoundness
public import LtsChebyshevErdos.ChebyshevSignedGiuga
public import LtsChebyshevErdos.AgohGiugaParity

/-!
# Palomar Comparator Challenge Targets (`Challenge.lean`)

Excluded from `defaultTargets` in `lakefile.toml`; holds intentional `sorry` stubs
matching the exact public types of `Solution.lean` for independent `lake comparator`
verification.
-/

@[expose] public section

namespace LtsChebyshevErdos.Challenge

open LtsChebyshevErdos.Erdos142
open LtsChebyshevErdos.EdenSeparation
open LtsChebyshevErdos.VerifierSoundness
open LtsChebyshevErdos.ChebyshevSignedGiuga
open LtsChebyshevErdos.AgohGiugaParity

theorem challenge_erdos142_R8_H2_false : ¬ LTS_Erdos142_R8_H2 := by sorry
theorem challenge_erdos142_R20_H2_false : ¬ LTS_Erdos142_R20_H2 := by sorry
theorem challenge_erdos142_monotonicity :
    ∀ {k₁ k₂ N : Nat}, 1 ≤ k₁ → k₁ ≤ k₂ → r k₁ N ≤ r k₂ N := by sorry
theorem challenge_erdos142_R21_asymptotic_refutation :
    ∀ (f : Nat → Nat → Nat) (k₀ : Nat), 4 ≤ k₀ →
      (∀ c N₀ : Nat, ∃ N : Nat, N₀ ≤ N ∧ c * f 3 N < f k₀ N) →
      ¬ LTS_Erdos142_R21_H2_Nat f := by sorry
theorem challenge_eden_variant3_separation :
    ∀ α₁ α₂ : Int,
      WeakEmbeddedStrangePred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 ∧
      ¬ FaithfulStrangeAttractorPred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 := by sorry
theorem challenge_signed_giuga_parity :
    ∀ G : SignedGiuga, (signedDefect G - (G.ps.length : Int) + 1) % 2 = 0 := by sorry
theorem challenge_signed_giuga_no_even_le_8 :
    ∀ G : SignedGiuga, 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 8 → False := by sorry
theorem challenge_strong_signed_giuga_no_even_le_26 :
    ∀ G : StrongSignedGiuga, 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 26 → False := by sorry
theorem challenge_strong_signed_giuga_mod3_no_even_le_35 :
    ∀ G : StrongSignedGiuga, 3 ∈ G.ps → 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 35 → False := by sorry
theorem challenge_agoh_giuga_mod3_kills_k_eq_1 :
    ∀ G : OddStrongGiuga, 3 ∈ G.ps → giugaK G % 2 = 0 ∧ 2 ≤ giugaK G := by sorry
theorem challenge_agoh_giuga_mod3_omega_ge_4097 :
    ∀ G : OddStrongGiuga, 3 ∈ G.ps → 4097 ≤ G.ps.length := by sorry
theorem challenge_frontier_soundOpenNeeded :
    (∀ t : ReductionTree, soundOpenNeeded t = some 0 ↔ isClosed t = true) ∧
    (∀ cs : List ReductionTree, sumOpenNeeded cs = some 0 ↔ allClosed cs = true) ∧
    (∀ alts : List ReductionTree, minOpenNeeded alts = some 0 ↔ anyClosed alts = true) := by sorry

end LtsChebyshevErdos.Challenge
