module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSAudit

@[expose] public section

namespace Challenge

open LTSAudit
open LTSAudit.CycleBlockSpectrum
open LTSAudit.SymMatrixTraceRank
open LTSAudit.A357127Complete
open LTSAudit.SolenoidalCurrentPDE
open LTSAudit.InsuranceRecurrenceDet
open LTSAudit.ScottPurityAndAME6
open LTSAudit.LeanLexerSoundness

def Prop_Erratum1_MO107437_C4_And_PhaseTransition : Prop :=
  IsZeroOneAdj c4Adj ∧ IsLoopFree c4Adj ∧ StronglyConnected c4Adj ∧
  c4Eigenvector (.inl ⟨1, by omega⟩) ≠ 0 ∧
  (∀ r : Fin 4 ⊕ Fin 4, blockMMulVec c4Adj c4Eigenvector r = GInt.I * c4Eigenvector r) ∧
  (∀ C S D x1 y1 x2 y2 : Int,
    0 < D → C * C + S * S = D * D → C < D →
    x1 + x2 = 2 * D - C → y1 + y2 = -S →
    x1 * x2 - y1 * y2 = (D - C) * (D - C) - S * S →
    x1 * y2 + x2 * y1 = -2 * S * (D - C) →
    (C < 0 → 0 < x1 ∧ 0 < x2) ∧ (C = 0 → x1 * x2 = 0) ∧ (0 < C → x1 < 0 ∨ x2 < 0))

def Prop_Erratum2_MO298064_InfiniteFamily_And_FiniteCounts : Prop :=
  (∀ p : Nat, IsPrime p → p % 4 = 3 → ∀ a : Fin p, a.val ≠ 0 →
    (∀ M : Sym2 p, M.isRank1 → M.traceMod ≠ 0) ∧
    (∃ M : Sym2 p, M.isRank1 ∧ M.traceMod = a.val)) ∧
  (countSym2 2 1 0 = 1 ∧ countSym2 2 1 1 = 2 ∧
   countSym3 2 3 0 = 12 ∧ countSym3 2 3 1 = 16 ∧
   countSym3 3 1 0 = 8 ∧ countSym3 3 1 1 = 9 ∧ countSym3 3 1 2 = 9 ∧
   countSym2 5 2 0 = 16 ∧ countSym2 5 2 1 = 21)

def Prop_Erratum3_A357127_CompleteResolution : Prop :=
  (∀ n p : Nat, 2 ≤ n → A357127Val n p → 2 ≤ p - n - 1 ∧ A357127Val (p - n - 1) p) ∧
  (∀ n m p r : Nat, 2 ≤ n → n < m → A357127Val n p → A357127Val m p →
    n * n + n + 1 = p * r →
    p = n + m + 1 ∧ Nat.gcd (n * n + n + 1) (m * m + m + 1) = p * Nat.gcd r (m - n)) ∧
  (A357127Val 35 97 ∧ A357127Val 61 97 ∧
   Nat.gcd (35 * 35 + 35 + 1) (61 * 61 + 61 + 1) = 1261 ∧
   Nat.gcd (35 * 35 + 35 + 1) (61 * 61 + 61 + 1) ≠ 97)

def Prop_Erratum4_MO331165_NonDegenerateSolenoidal : Prop :=
  (∀ B : ConstVec3, divF (crossConst B witnessCurrent) = 0) ∧
  (∀ E y z : Int, 0 < E →
    0 < SmoothField.evalScaled E y z witnessRho ∧
    0 < SmoothField.evalScaled E y z (gradF witnessRho).f0 ∧
    ∀ a d : Int, 0 < d →
      d * SmoothField.evalScaled E y z witnessV.f1 ≠
        a * SmoothField.evalScaled E y z (gradF witnessRho).f1)

def Prop_Erratum5_MO217457_NonDegenerateInsuranceDet : Prop :=
  RatQ.Lt 0 (witnessMarg 0) ∧ RatQ.Lt (witnessMarg 0) 1 ∧
  RatQ.Lt 0 (witnessTotal 0) ∧ RatQ.Lt (witnessTotal 0) 1 ∧
  RatQ.Eqv (detAtW 1 1) (RatQ.ofInt 16) ∧ RatQ.Eqv (detAtW 1 2) (RatQ.ofInt 10) ∧
  RatQ.Eqv (detAtW 2 0) (RatQ.ofInt (-7)) ∧ RatQ.Eqv (detAtW 2 1) (RatQ.ofInt (-1)) ∧
  RatQ.Lt (detAtW 1 2) (detAtW 1 1) ∧ RatQ.Lt (detAtW 2 0) (detAtW 2 1)

def Prop_ChainB_ScottPurity_And_AME6 : Prop :=
  (∀ (N : Nat), 1 ≤ N → ∀ (ρ : Fin N → Fin N → GInt), (∀ i, (ρ i i).im = 0) →
    let T : Int := sumInt (fun i => (ρ i i).re)
    let Nz : Int := Int.ofNat N
    let P : Int := sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j)))
    T * T ≤ Nz * P ∧
    (Nz * P = T * T ↔ ∀ i j : Fin N, GInt.ofInt Nz * ρ i j = if i = j then GInt.ofInt T else 0)) ∧
  (all20Cuts.length = 20 ∧
   all20Cuts.all isPerfectCut = true ∧
   all20Cuts.all (fun c => cutScaledPurity c == 512) = true ∧
   (List.range 64).all (fun a =>
     (List.range 64).all (fun b =>
       let w := pauliWeight6 a b
       if 1 ≤ w && w ≤ 3 then w5PauliExpect a b == 0 else true)) = true)

def Prop_ChainB_LeanLexerSoundness : Prop :=
  (containsSublist liveToken (naiveStripAux .code desyncWitness) = false ∧
   containsSublist liveToken (charAwareStripAux .code desyncWitness) = true) ∧
  (∀ c : Char, ∀ cmt rest : List Char,
    c ≠ '\\' → c ≠ '\'' → c ≠ '\n' → (∀ ch, ch ∈ cmt → ch ≠ '\n') →
    charAwareStripAux .code
      ('\'' :: c :: '\'' :: '-' :: '-' :: (cmt ++ '\n' :: rest)) =
      '\'' :: c :: '\'' :: ' ' :: ' ' ::
        (List.replicate cmt.length ' ' ++ '\n' :: charAwareStripAux .code rest))

end Challenge
