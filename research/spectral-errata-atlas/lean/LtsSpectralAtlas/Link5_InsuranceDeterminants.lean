module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas.Core

/-!
# Link 5 — `mo-217457` Erratum & Non-Degenerate Insurance Recurrence Determinant Dichotomy

Audit target: `lefttosolve2/open-math-agents` commit `c9fb3b6d` (`proofs/mo-217457.lean`,
confirmed in `content/open_review.json` under PR #28432).

1. **LTS Erratum (Golf-Overwrite Destruction of 1,000-Line Proof):**
   `open_review.json` certifies a *"~1000-line random-walk / substochastic-matrix argument"*
   that *"also proves weak monotonicity for independent claims"*, yet `proofs/mo-217457.lean`
   on `main` is a **12-line degenerate witness (`X₂ ≡ 0, X₃ ≡ 0`, two claims identically zero)**
   yielding `D₀ = D₁ = 1`.
2. **Theorem 5A (`mo217457_lts_degenerate_zero_claims_certificate`):** Certifies exact
   rational evaluation on LTS's degenerate law (`b₀ = c₀ = 1`, `D₀ = D₁ = 1`).
3. **Theorem 5B (`mo217457_nondegenerate_strict_refutation`):** For the explicit 3-atom
   joint distribution `P(0,0,0) = 1/2, P(1,1,1) = 1/3, P(1,0,0) = 1/6`:
   - ALL THREE claims are strictly non-degenerate (`a₀ = 1/2, b₀ = 2/3, c₀ = 2/3, s₀ = 1/2`,
     every marginal zero-mass strictly in `(0, 1)`),
   - BOTH strict monotonicity claims of MO #217457 fail STRICTLY:
     - `D = (1, 9/4, 3, 7/3)` so **`D₃ = 7/3 < 3 = D₂`**, AND
     - `D̃ = (-2, -7/4, -4)` so **`D̃₁ = -7/4 > -2 = D̃₀`**!
4. **Theorem 5C (`mo217457_independent_bern_half_geometric_growth`):** For independent
   `Bern(1/2)³` (`P(x₁,x₂,x₃) = 1/8` on `{0,1}³`), proves exact strict monotonicity
   `D = (1, 4, 28, 196, 1372)` and `D̃ = (-3, -16, -112, -784)` (exact geometric ratio `7`).
-/

namespace LtsSpectralAtlas.Link5

open LtsSpectralAtlas LtsSpectralAtlas.QPair

/-- Finite joint distribution on `ℕ³` represented as a list of `((x1, x2, x3), weight)` pairs. -/
public abbrev FinitePMF := List ((Nat × Nat × Nat) × QPair)

@[expose] public def sumQ : List QPair → QPair
  | [] => QPair.ofInt 0
  | q :: qs => q + sumQ qs

@[expose] public def totalWeight (p : FinitePMF) : QPair :=
  sumQ (p.map Prod.snd)

@[expose] public def massOf (p : FinitePMF) (proj : Nat × Nat × Nat → Nat) (k : Nat) : QPair :=
  sumQ ((p.filter (fun kv => proj kv.1 == k)).map Prod.snd)

@[expose] public def massA (p : FinitePMF) (k : Nat) : QPair := massOf p (fun v => v.1) k
@[expose] public def massB (p : FinitePMF) (k : Nat) : QPair := massOf p (fun v => v.2.1) k
@[expose] public def massC (p : FinitePMF) (k : Nat) : QPair := massOf p (fun v => v.2.2) k
@[expose] public def massS (p : FinitePMF) (k : Nat) : QPair := massOf p (fun v => v.1 + v.2.1 + v.2.2) k

@[expose] public def sumRangeQ (n : Nat) (f : Nat → QPair) : QPair :=
  match n with
  | 0 => QPair.ofInt 0
  | k + 1 => sumRangeQ k f + f k

/-- Structurally recursive prefix history `[u_n, u_{n-1}, ..., u_0]` for the verbatim linear
    recurrence from `statements/mo-217457.lean` over exact `QPair`. -/
@[expose] public def seqListQ (s force : Nat → QPair) (u0 u1 u2 : QPair) : Nat → List QPair
  | 0 => [u0]
  | 1 => [u1, u0]
  | 2 => [u2, u1, u0]
  | n + 3 =>
    let prev := seqListQ s force u0 u1 u2 (n + 2)
    let u_n := prev.getD 2 (QPair.ofInt 0)
    let conv := sumRangeQ (n + 2) (fun k => s (k + 1) * prev.getD k (QPair.ofInt 0))
    ((u_n + force (n + 3) - conv) / s 0) :: prev

/-- Verbatim linear recurrence from `statements/mo-217457.lean` over exact `QPair`. -/
@[expose] public def seqQ (s force : Nat → QPair) (u0 u1 u2 : QPair) (n : Nat) : QPair :=
  (seqListQ s force u0 u1 u2 n).headD (QPair.ofInt 0)

@[expose] public def alphaQ (p : FinitePMF) (n : Nat) : QPair :=
  let b0 := massB p 0
  let c0 := massC p 0
  seqQ (massS p) (fun m => -(massA p (m - 2)))
    (QPair.ofInt 1) (QPair.ofInt 0) (-(QPair.ofInt 1) / (b0 * c0)) n

@[expose] public def betaQ (p : FinitePMF) (n : Nat) : QPair :=
  let b0 := massB p 0
  let c0 := massC p 0
  let c1 := massC p 1
  seqQ (massS p)
    (fun m => -(massA p (m - 2)) * c0 + c0 * sumRangeQ m (fun k => massA p k * massB p (m - 1 - k)))
    (QPair.ofInt 0) (QPair.ofInt 1) (-(c1 / c0) - (QPair.ofInt 1 / b0)) n

@[expose] public def detAtQ (p : FinitePMF) (h n : Nat) : QPair :=
  alphaQ p n * betaQ p (n + h) - betaQ p n * alphaQ p (n + h)

/-! ### 1. LTS's Degenerate Witness (`X₂ ≡ 0, X₃ ≡ 0`) -/

@[expose] public def ltsDegeneratePMF : FinitePMF :=
  [((0, 0, 0), QPair.mkPos 1 2),
   ((1, 0, 0), QPair.mkPos 1 2)]

public theorem mo217457_lts_degenerate_zero_claims_certificate :
    QPair.eqv (totalWeight ltsDegeneratePMF) (QPair.ofInt 1) ∧
    QPair.eqv (massB ltsDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.eqv (massC ltsDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ ltsDegeneratePMF 1 0) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ ltsDegeneratePMF 1 1) (QPair.ofInt 1) := by
  decide

/-! ### 2. Our Strictly Positive Non-Degenerate Dependent Refutation -/

@[expose] public def nonDegeneratePMF : FinitePMF :=
  [((0, 0, 0), QPair.mkPos 1 2),
   ((1, 1, 1), QPair.mkPos 1 3),
   ((1, 0, 0), QPair.mkPos 1 6)]

/-- **Theorem 5B (Strictly Non-Degenerate Dependent Refutation of MO #217457):**
    Under `nonDegeneratePMF`:
    - Total probability = `1`, all weights strictly positive,
    - Every marginal zero-mass lies strictly in `(0, 1)`:
      `a₀ = 1/2`, `b₀ = 2/3`, `c₀ = 2/3`, `s₀ = 1/2`,
    - Exact determinant values `D₀ = 1`, `D₁ = 9/4`, `D₂ = 3`, `D₃ = 7/3` (**strict drop `D₃ < D₂`!**),
    - Exact gap-2 values `D̃₀ = -2`, `D̃₁ = -7/4`, `D̃₂ = -4` (**strict rise `D̃₀ < D̃₁`!**). -/
public theorem mo217457_nondegenerate_strict_refutation :
    QPair.eqv (totalWeight nonDegeneratePMF) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (massA nonDegeneratePMF 0) ∧
    QPair.lt (massA nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (massB nonDegeneratePMF 0) ∧
    QPair.lt (massB nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (massC nonDegeneratePMF 0) ∧
    QPair.lt (massC nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (massS nonDegeneratePMF 0) ∧
    QPair.lt (massS nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 1 0) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 1 1) (QPair.mkPos 9 4) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 1 2) (QPair.ofInt 3) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 1 3) (QPair.mkPos 7 3) ∧
    QPair.lt (detAtQ nonDegeneratePMF 1 3) (detAtQ nonDegeneratePMF 1 2) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 2 0) (QPair.ofInt (-2)) ∧
    QPair.eqv (detAtQ nonDegeneratePMF 2 1) (QPair.mkPos (-7) 4) ∧
    QPair.lt (detAtQ nonDegeneratePMF 2 0) (detAtQ nonDegeneratePMF 2 1) := by
  decide

/-! ### 3. Independent `Bern(1/2)³` Positive Comparison -/

@[expose] public def indepBernHalfPMF : FinitePMF :=
  [((0, 0, 0), QPair.mkPos 1 8), ((0, 0, 1), QPair.mkPos 1 8),
   ((0, 1, 0), QPair.mkPos 1 8), ((0, 1, 1), QPair.mkPos 1 8),
   ((1, 0, 0), QPair.mkPos 1 8), ((1, 0, 1), QPair.mkPos 1 8),
   ((1, 1, 0), QPair.mkPos 1 8), ((1, 1, 1), QPair.mkPos 1 8)]

public theorem mo217457_independent_bern_half_geometric_growth :
    QPair.eqv (totalWeight indepBernHalfPMF) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 1 0) (QPair.ofInt 1) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 1 1) (QPair.ofInt 4) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 1 2) (QPair.ofInt 28) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 1 3) (QPair.ofInt 196) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 1 4) (QPair.ofInt 1372) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 2 0) (QPair.ofInt (-3)) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 2 1) (QPair.ofInt (-16)) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 2 2) (QPair.ofInt (-112)) ∧
    QPair.eqv (detAtQ indepBernHalfPMF 2 3) (QPair.ofInt (-784)) := by
  decide

end LtsSpectralAtlas.Link5
