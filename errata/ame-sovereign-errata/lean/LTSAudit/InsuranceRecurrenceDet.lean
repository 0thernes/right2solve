module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSAudit.GaussianInt

/-!
# Erratum 5 (`mo-217457`): Non-Degenerate Rational Counterexample to the Insurance-Recurrence Determinant Conjecture

Addresses Left to Solve `proofs/mo-217457.lean`, where post-review proof golfing replaced
the reviewed ~1,000-line random-walk analysis with a degenerate `(X, 0, 0)` distribution
where two of the three claim random variables are identically zero (`b_0 = c_0 = 1`).
-/

@[expose] public section

namespace LTSAudit.InsuranceRecurrenceDet

open LTSAudit

/-- Exact rational sum `∑_{k=0}^{n-1} f k`. -/
def ratSum : Nat → (Nat → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => ratSum n f + f n

/-- Structurally recursive fuel-bounded evaluator for the exact linear recurrence of
`OMA.S_mo_217457.seq`:
`u(n+3) = (u(n) + force(n+3) - ∑_{k=0}^{n+1} s(k+1) * u(n+2-k)) / s(0)`.
Using structural recursion on `fuel` guarantees pure kernel reduction with zero `WellFounded.fix`. -/
def seqQFuel (s force : Nat → RatQ) (u0 u1 u2 : RatQ) : Nat → Nat → RatQ
  | 0, _ => 0
  | _ + 1, 0 => u0
  | _ + 1, 1 => u1
  | _ + 1, 2 => u2
  | fuel + 1, n + 3 =>
    let conv := ratSum (n + 2) (fun k => s (k + 1) * seqQFuel s force u0 u1 u2 fuel (n + 2 - k))
    (seqQFuel s force u0 u1 u2 fuel n + force (n + 3) - conv) / s 0

/-- Exact recurrence sequence `seqQ s force u0 u1 u2 n`. -/
def seqQ (s force : Nat → RatQ) (u0 u1 u2 : RatQ) (n : Nat) : RatQ :=
  seqQFuel s force u0 u1 u2 (n + 1) n

/-- Exact witness marginal PMF `a(k) = b(k) = c(k)`: `P(X = 0) = 1/4`, `P(X = 1) = 3/4`. -/
def witnessMarg : Nat → RatQ
  | 0 => RatQ.mkQ 1 4 (by omega)
  | 1 => RatQ.mkQ 3 4 (by omega)
  | _ => 0

/-- Exact witness total-claim PMF `s(k) = P(X + Y + Z = k)`: `s(0) = 1/4`, `s(3) = 3/4`. -/
def witnessTotal : Nat → RatQ
  | 0 => RatQ.mkQ 1 4 (by omega)
  | 3 => RatQ.mkQ 3 4 (by omega)
  | _ => 0

def alphaW : Nat → RatQ :=
  let a := witnessMarg
  let b := witnessMarg
  let c := witnessMarg
  seqQ witnessTotal (fun n => -(a (n - 2))) 1 0 (-(RatQ.ofInt 1) / (b 0 * c 0))

def betaW : Nat → RatQ :=
  let a := witnessMarg
  let b := witnessMarg
  let c := witnessMarg
  seqQ witnessTotal
    (fun n => -(a (n - 2)) * c 0 + c 0 * ratSum n (fun k => a k * b (n - 1 - k)))
    0 1 (-(c 1) / c 0 - (RatQ.ofInt 1) / b 0)

def detAtW (h n : Nat) : RatQ :=
  alphaW n * betaW (n + h) - betaW n * alphaW (n + h)

theorem witness_pmf_nondegenerate :
    RatQ.Eqv (witnessMarg 0 + witnessMarg 1) 1 ∧
    RatQ.Eqv (witnessTotal 0 + witnessTotal 3) 1 ∧
    RatQ.Lt 0 (witnessMarg 0) ∧ RatQ.Lt (witnessMarg 0) 1 ∧
    RatQ.Lt 0 (witnessTotal 0) ∧ RatQ.Lt (witnessTotal 0) 1 := by
  decide

theorem witness_alpha_beta_exact :
    RatQ.Eqv (alphaW 0) (RatQ.ofInt 1) ∧
    RatQ.Eqv (alphaW 1) (RatQ.ofInt 0) ∧
    RatQ.Eqv (alphaW 2) (RatQ.ofInt (-16)) ∧
    RatQ.Eqv (alphaW 3) (RatQ.ofInt 1) ∧
    RatQ.Eqv (alphaW 4) (RatQ.ofInt 0) ∧
    RatQ.Eqv (alphaW 5) (RatQ.ofInt (-16)) ∧
    RatQ.Eqv (betaW 0) (RatQ.ofInt 0) ∧
    RatQ.Eqv (betaW 1) (RatQ.ofInt 1) ∧
    RatQ.Eqv (betaW 2) (RatQ.ofInt (-7)) ∧
    RatQ.Eqv (betaW 3) (RatQ.mkQ (-3) 16 (by omega)) ∧
    RatQ.Eqv (betaW 4) (RatQ.ofInt 1) ∧
    RatQ.Eqv (betaW 5) (RatQ.ofInt (-7)) := by
  decide

theorem mo217457_nondegenerate_refutation :
    RatQ.Eqv (detAtW 1 0) (RatQ.ofInt 1) ∧
    RatQ.Eqv (detAtW 1 1) (RatQ.ofInt 16) ∧
    RatQ.Eqv (detAtW 1 2) (RatQ.ofInt 10) ∧
    RatQ.Eqv (detAtW 1 3) (RatQ.ofInt 1) ∧
    RatQ.Eqv (detAtW 1 4) (RatQ.ofInt 16) ∧
    RatQ.Eqv (detAtW 2 0) (RatQ.ofInt (-7)) ∧
    RatQ.Eqv (detAtW 2 1) (RatQ.ofInt (-1)) ∧
    RatQ.Eqv (detAtW 2 2) (RatQ.ofInt (-16)) ∧
    RatQ.Eqv (detAtW 2 3) (RatQ.ofInt (-10)) ∧
    RatQ.Lt (detAtW 1 2) (detAtW 1 1) ∧
    RatQ.Lt (detAtW 2 0) (detAtW 2 1) := by
  decide

end LTSAudit.InsuranceRecurrenceDet
