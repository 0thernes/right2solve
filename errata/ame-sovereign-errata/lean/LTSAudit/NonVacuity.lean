module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSAudit.CycleBlockSpectrum
public import LTSAudit.SymMatrixTraceRank
public import LTSAudit.A357127Complete
public import LTSAudit.SolenoidalCurrentPDE
public import LTSAudit.InsuranceRecurrenceDet
public import LTSAudit.ScottPurityAndAME6
public import LTSAudit.LeanLexerSoundness

@[expose] public section

namespace LTSAudit.NonVacuity

open LTSAudit
open LTSAudit.CycleBlockSpectrum
open LTSAudit.SymMatrixTraceRank
open LTSAudit.A357127Complete
open LTSAudit.SolenoidalCurrentPDE
open LTSAudit.InsuranceRecurrenceDet
open LTSAudit.ScottPurityAndAME6
open LTSAudit.LeanLexerSoundness

theorem nonvacuity_cycle_phase_c4 :
    let C : Int := 0; let S : Int := 1; let D : Int := 1
    let x1 : Int := 0; let y1 : Int := -1
    let x2 : Int := 2; let y2 : Int := 0
    0 < D ∧ C * C + S * S = D * D ∧ C < D ∧
    x1 + x2 = 2 * D - C ∧ y1 + y2 = -S ∧
    x1 * x2 - y1 * y2 = (D - C) * (D - C) - S * S ∧
    x1 * y2 + x2 * y1 = -2 * S * (D - C) := by
  decide

theorem nonvacuity_primes_3mod4 :
    IsPrime 3 ∧ 3 % 4 = 3 ∧
    IsPrime 7 ∧ 7 % 4 = 3 ∧
    IsPrime 11 ∧ 11 % 4 = 3 := by
  exact ⟨isPrime_of_bool (by decide), by decide,
         isPrime_of_bool (by decide), by decide,
         isPrime_of_bool (by decide), by decide⟩

theorem nonvacuity_a357127_n2 :
    A357127Val 2 7 ∧ A357127Val 4 7 := by
  have hp7 : IsPrime 7 := isPrime_of_bool (by decide)
  constructor
  · refine ⟨⟨hp7, ⟨1, by decide⟩, ?_⟩, by omega⟩
    intro q _hq hd
    have h7 : 2 ^ 3 - 1 = 7 := by decide
    rw [h7] at hd
    exact Nat.le_of_dvd (by omega) hd
  · refine ⟨⟨hp7, ⟨9, by decide⟩, ?_⟩, by omega⟩
    intro q hq hd
    have h63 : 4 ^ 3 - 1 = 9 * 7 := by decide
    rw [h63] at hd
    cases prime_dvd_mul hq hd with
    | inl h9 =>
      have h33 : 9 = 3 * 3 := by decide
      rw [h33] at h9
      cases prime_dvd_mul hq h9 with
      | inl h3 => have := Nat.le_of_dvd (by omega) h3; omega
      | inr h3 => have := Nat.le_of_dvd (by omega) h3; omega
    | inr h7 => exact Nat.le_of_dvd (by omega) h7

theorem nonvacuity_scott_purity_2x2 :
    let ρ : Fin 2 → Fin 2 → GInt := fun i j => if i = j then GInt.one else GInt.zero
    (∀ i, (ρ i i).im = 0) ∧
    sumInt (fun i => (ρ i i).re) = 2 ∧
    sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j))) = 2 := by
  decide

theorem nonvacuity_lexer_immunity :
    '«' ≠ '\\' ∧ '«' ≠ '\'' ∧ '«' ≠ '\n' ∧
    ∀ ch, ch ∈ [' ','»',' ','/','-'] → ch ≠ '\n' := by
  decide

end LTSAudit.NonVacuity
