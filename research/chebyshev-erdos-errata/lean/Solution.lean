module

public import LtsChebyshevErdos

/-!
# Palomar Comparator Solution Exports (`Solution.lean`)

Exports every headline theorem matching `Challenge.lean` with zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and zero `Classical.choice`.
-/

@[expose] public section

namespace LtsChebyshevErdos.Challenge

open LtsChebyshevErdos.Erdos142
open LtsChebyshevErdos.EdenSeparation
open LtsChebyshevErdos.VerifierSoundness
open LtsChebyshevErdos.ChebyshevSignedGiuga
open LtsChebyshevErdos.AgohGiugaParity

theorem challenge_erdos142_R8_H2_false : ¬ LTS_Erdos142_R8_H2 :=
  erdos142_R8_H2_false

theorem challenge_erdos142_R20_H2_false : ¬ LTS_Erdos142_R20_H2 :=
  erdos142_R20_H2_false

theorem challenge_erdos142_monotonicity :
    ∀ {k₁ k₂ N : Nat}, 1 ≤ k₁ → k₁ ≤ k₂ → r k₁ N ≤ r k₂ N :=
  fun hk1 hk => erdos142_correct_monotonicity hk1 hk

theorem challenge_erdos142_R21_asymptotic_refutation :
    ∀ (f : Nat → Nat → Nat) (k₀ : Nat), 4 ≤ k₀ →
      (∀ c N₀ : Nat, ∃ N : Nat, N₀ ≤ N ∧ c * f 3 N < f k₀ N) →
      ¬ LTS_Erdos142_R21_H2_Nat f :=
  erdos142_R21_H2_refutation_from_ratio_growth

theorem challenge_eden_variant3_separation :
    ∀ α₁ α₂ : Int,
      WeakEmbeddedStrangePred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 ∧
      ¬ FaithfulStrangeAttractorPred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 :=
  eden_variant3_strict_separation

theorem challenge_signed_giuga_parity :
    ∀ G : SignedGiuga, (signedDefect G - (G.ps.length : Int) + 1) % 2 = 0 :=
  signed_giuga_parity

theorem challenge_signed_giuga_no_even_le_8 :
    ∀ G : SignedGiuga, 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 8 → False :=
  signed_giuga_no_even_le_8

theorem challenge_strong_signed_giuga_no_even_le_26 :
    ∀ G : StrongSignedGiuga, 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 26 → False :=
  strong_signed_giuga_no_even_le_26

theorem challenge_strong_signed_giuga_mod3_no_even_le_35 :
    ∀ G : StrongSignedGiuga, 3 ∈ G.ps → 1 ≤ G.ps.length → G.ps.length % 2 = 0 → G.ps.length ≤ 35 → False :=
  strong_signed_giuga_mod3_no_even_le_35

theorem challenge_agoh_giuga_mod3_kills_k_eq_1 :
    ∀ G : OddStrongGiuga, 3 ∈ G.ps → giugaK G % 2 = 0 ∧ 2 ≤ giugaK G :=
  agoh_giuga_mod3_kills_k_eq_1

theorem challenge_agoh_giuga_mod3_omega_ge_4097 :
    ∀ G : OddStrongGiuga, 3 ∈ G.ps → 4097 ≤ G.ps.length :=
  agoh_giuga_mod3_omega_ge_4097

theorem challenge_frontier_soundOpenNeeded :
    (∀ t : ReductionTree, soundOpenNeeded t = some 0 ↔ isClosed t = true) ∧
    (∀ cs : List ReductionTree, sumOpenNeeded cs = some 0 ↔ allClosed cs = true) ∧
    (∀ alts : List ReductionTree, minOpenNeeded alts = some 0 ↔ anyClosed alts = true) :=
  soundOpenNeeded_eq_zero_iff

end LtsChebyshevErdos.Challenge
