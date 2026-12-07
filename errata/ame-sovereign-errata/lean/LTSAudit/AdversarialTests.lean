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

namespace LTSAudit.AdversarialTests

open LTSAudit
open LTSAudit.CycleBlockSpectrum
open LTSAudit.SymMatrixTraceRank
open LTSAudit.A357127Complete
open LTSAudit.SolenoidalCurrentPDE
open LTSAudit.ScottPurityAndAME6

def w5TamperedAmp (x : Nat) : Int :=
  if x == 0 then -w5Amp 0 else w5Amp x

def cutGramEntryTampered (s sc : List Nat) (u w : Nat) : Int :=
  (List.range 8).foldl
    (fun acc v => acc + w5TamperedAmp (mergeCut s sc u v) * w5TamperedAmp (mergeCut s sc w v)) 0

def isPerfectCutTampered (cut : List Nat × List Nat) : Bool :=
  (List.range 8).all fun u =>
    (List.range 8).all fun w =>
      cutGramEntryTampered cut.1 cut.2 u w == (if u == w then 8 else 0)

theorem adversarial_tampered_w5_fails_ame6 :
    all20Cuts.all isPerfectCutTampered = false := by
  decide

theorem adversarial_const_density_vanishing_grad :
    gradF SmoothField.one = ⟨0, 0, 0⟩ ∧
    gradF witnessRho ≠ ⟨0, 0, 0⟩ := by
  decide

theorem adversarial_a357127_n16_degenerate :
    ∀ p : Nat, ¬ A357127Val 16 p := by
  intro p ⟨hgpf, hgt⟩
  have hfac : 16 ^ 3 - 1 = 9 * (5 * (7 * 13)) := by decide
  have hdvd : p ∣ 9 * (5 * (7 * 13)) := by rw [← hfac]; exact hgpf.2.1
  have hp := hgpf.1
  cases prime_dvd_mul hp hdvd with
  | inl h9 => have := Nat.le_of_dvd (by omega) h9; omega
  | inr h1 =>
    cases prime_dvd_mul hp h1 with
    | inl h5 => have := Nat.le_of_dvd (by omega) h5; omega
    | inr h2 =>
      cases prime_dvd_mul hp h2 with
      | inl h7 => have := Nat.le_of_dvd (by omega) h7; omega
      | inr h13 => have := Nat.le_of_dvd (by omega) h13; omega

theorem adversarial_routh_sign_separation :
    (-2 * (-1 : Int) * (1 - (-1)) * (2 * ((-1) - 1) * ((-1) - 1) + 1 * 1) = 36) ∧
    (-2 * (3 : Int) * (5 - 3) * (2 * (3 - 5) * (3 - 5) + 5 * 5) = -396) := by
  decide

theorem adversarial_non_maximally_mixed_strict_purity :
    let ρ : Fin 2 → Fin 2 → GInt := fun i j => if i.val == 0 && j.val == 0 then GInt.ofInt 2 else 0
    let T := sumInt (fun i => (ρ i i).re)
    let P := sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j)))
    T * T < 2 * P := by
  decide

end LTSAudit.AdversarialTests
