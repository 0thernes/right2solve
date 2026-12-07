import LtsErrata.RatExact

/-!
# Errata E2 (`mo-217457`), E10 (`arxiv-2603.18243`), and E11 (`tools/lint.py` V1)

## 1. Erratum E2 (`mo-217457` — Strictly Non-Degenerate & Full-Support Refutations)
`lefttosolve2/open-math-agents/content/open_review.json` claims `proofs/mo-217457.lean` is a
"~1000-line random-walk / substochastic-matrix argument" that "also proves weak monotonicity for
independent claims". On `main` (`db57a046e3d54f637d35d9d9bae73afc8a145fe0`), `proofs/mo-217457.lean`
is actually a 13-line degenerate point-mass witness (`Bernoulli(1/2) × {0} × {0}`) where claims
2 and 3 are identically zero, yielding only equality `D₁(0) = D₁(1) = 1`.

We implement the EXACT literal recurrence `seq`, `alpha`, `beta`, `detAt` from
`statements/mo-217457.lean` over exact GCD-reduced rationals (`LtsErrata.RatExact.Q`), using
structural prefix recursion so the kernel reduces every determinant directly without well-founded
barriers, AND we prove `seqQ_step` certifying that our structural evaluator satisfies the literal
recurrence equation from `OMA.S_mo_217457.seq` for every `n : Nat`.

We certify TWO genuine counterexamples:
1. **Non-degenerate comonotonic PMF `W₁`** (`P(0,0,0) = P(1,1,1) = 1/2`, every marginal strictly
   `Bernoulli(1/2)`): `D₁ = [1, 4, 4, 1]` (`D₁(3) = 1 < 4 = D₁(2)`) and
   `D₂ = [-3, -1]` (`D₂(1) = -1 > -3 = D₂(0)`), strictly refuting even weak monotonicity!
2. **Strict full-support 8-corner positive PMF `W₂`** (`P(0,0,0) = P(1,1,1) = 7/16`, every other
   corner of `{0,1}³` has strictly positive mass `1/48 > 0`, every marginal strictly `Bernoulli(1/2)`):
   `D₁(3) = 144/49 < 36/7 = D₁(2)` AND `D₂(1) = -12/7 > -3 = D₂(0)` — strictly refuting even
   weak monotonicity under strict full positive support!

## 2. Erratum E10 (`arxiv-2603.18243` — Fixed-Cutoff Density Obstruction)
`statements/arxiv-2603.18243.lean` hardcodes sample depth `N = 10,000` before sending the base
cutoff `B → ∞`, claiming natural density `1/12`. We prove in exact arithmetic that ANY predicate
holding on contiguous blocks `[M + 1, M + K]` with `K / M ≥ δ > 0` CANNOT converge to any
density `L < 1`.

## 3. Erratum E11 (`tools/lint.py` V1 — Formal Verifier Soundness Separation)
We formalize `bodyOnlyLint` (mirroring `tools/lint.py` L429–440) vs `transitiveLint` (our hardened
transitive-closure verifier) on finite declaration graphs, proving both soundness separation and
bounded completeness.
-/

namespace LtsErrata.NonDegenerateInsuranceAndVerifier

open LtsErrata.RatExact

/-!
## Exact GCD-Reduced Rational Combinators (Proven Equivalent to `Q.eqQ`)
-/

def qZero : Q := Q.ofInt 0
def qOne : Q := Q.ofInt 1
def mkQ (num : Int) (den : Nat) (h : 0 < den := by omega) : Q := Q.mkPos num den h

/-- Exact GCD reduction preserving rational value (`Q.eqQ (qReduce a) a`). -/
def qReduce (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if _hg : 0 < g then
    let d := a.den / g
    if hd : 0 < d then
      ⟨a.num / (g : Int), d, hd⟩
    else a
  else a

def qAdd (a b : Q) : Q := qReduce (Q.add a b)
def qNeg (a : Q) : Q := Q.neg a
def qSub (a b : Q) : Q := qReduce (Q.sub a b)
def qMul (a b : Q) : Q := qReduce (Q.mul a b)

/-- Totalized exact division matching Lean's `x / 0 = 0` convention; all divisors in our
counterexamples (`s 0`, `b 0`, `c 0`) are strictly positive! -/
def qDiv (a b : Q) : Q :=
  if hb : b.num ≠ 0 then qReduce (Q.div a b hb) else qZero

/-- Prove `qReduce a` is strictly equal as a rational number to `a` (`Q.eqQ (qReduce a) a`)! -/
theorem qReduce_eqQ (a : Q) : Q.eqQ (qReduce a) a := by
  unfold qReduce
  dsimp only
  split
  · rename_i hg
    split
    · rename_i hd
      unfold Q.eqQ
      let g := Nat.gcd a.num.natAbs a.den
      have hgd : g ∣ a.den := Nat.gcd_dvd_right a.num.natAbs a.den
      have hgn : g ∣ a.num.natAbs := Nat.gcd_dvd_left a.num.natAbs a.den
      have hden_eq : g * (a.den / g) = a.den := Nat.mul_div_cancel' hgd
      have hnum_eq : (g : Int) * (a.num / (g : Int)) = a.num := by
        rcases hgn with ⟨k, hk⟩
        have hg_ne : (g : Int) ≠ 0 := by omega
        by_cases hneg : 0 ≤ a.num
        · have ha : a.num = (g : Int) * (k : Int) := by
            have : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg hneg
            rw [← this, hk, Int.natCast_mul]
          rw [ha, Int.mul_ediv_cancel_left _ hg_ne]
        · have ha : a.num = (g : Int) * (-(k : Int)) := by
            have : (a.num.natAbs : Int) = -a.num := by omega
            have : -a.num = (g : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
            rw [Int.mul_neg]; omega
          rw [ha, Int.mul_ediv_cancel_left _ hg_ne]
      have hdenI : ((a.den : Nat) : Int) = (g : Int) * ((a.den / g : Nat) : Int) := by
        conv => lhs; rw [← hden_eq]
        rw [Int.natCast_mul]
      calc (a.num / (g : Int)) * (a.den : Int)
          = (a.num / (g : Int)) * ((g : Int) * ((a.den / g : Nat) : Int)) := by rw [hdenI]
        _ = ((g : Int) * (a.num / (g : Int))) * ((a.den / g : Nat) : Int) := by grind
        _ = a.num * ((a.den / g : Nat) : Int) := by rw [hnum_eq]
    · exact Q.eqQ_refl a
  · exact Q.eqQ_refl a

/-!
## Part 1: Erratum E2 (`mo-217457`) — Exact Literal Recurrence & Non-Degenerate Counterexamples
-/

/-- A finite joint PMF supported on `{0, 1}³` with exact rational weights. -/
structure PMF3 where
  w000 : Q
  w001 : Q
  w010 : Q
  w011 : Q
  w100 : Q
  w101 : Q
  w110 : Q
  w111 : Q

def PMF3.totalMassSum (p : PMF3) : Q :=
  qAdd (qAdd (qAdd p.w000 p.w001) (qAdd p.w010 p.w011))
       (qAdd (qAdd p.w100 p.w101) (qAdd p.w110 p.w111))

def PMF3.margA (p : PMF3) : Nat → Q
  | 0 => qAdd (qAdd p.w000 p.w001) (qAdd p.w010 p.w011)
  | 1 => qAdd (qAdd p.w100 p.w101) (qAdd p.w110 p.w111)
  | _ => qZero

def PMF3.margB (p : PMF3) : Nat → Q
  | 0 => qAdd (qAdd p.w000 p.w001) (qAdd p.w100 p.w101)
  | 1 => qAdd (qAdd p.w010 p.w011) (qAdd p.w110 p.w111)
  | _ => qZero

def PMF3.margC (p : PMF3) : Nat → Q
  | 0 => qAdd (qAdd p.w000 p.w010) (qAdd p.w100 p.w110)
  | 1 => qAdd (qAdd p.w001 p.w011) (qAdd p.w101 p.w111)
  | _ => qZero

def PMF3.totalDist (p : PMF3) : Nat → Q
  | 0 => p.w000
  | 1 => qAdd (qAdd p.w001 p.w010) p.w100
  | 2 => qAdd (qAdd p.w011 p.w101) p.w110
  | 3 => p.w111
  | _ => qZero

/-- Exact validity predicate matching `statements/mo-217457.lean` (`PMF`, `0 < s(0) < 1`). -/
abbrev PMF3.IsValid (p : PMF3) : Prop :=
  Q.leQ qZero p.w000 ∧ Q.leQ qZero p.w001 ∧
  Q.leQ qZero p.w010 ∧ Q.leQ qZero p.w011 ∧
  Q.leQ qZero p.w100 ∧ Q.leQ qZero p.w101 ∧
  Q.leQ qZero p.w110 ∧ Q.leQ qZero p.w111 ∧
  Q.eqQ p.totalMassSum qOne ∧
  Q.ltQ qZero (p.totalDist 0) ∧
  Q.ltQ (p.totalDist 0) qOne

/-- Non-degenerate marginals predicate: ALL THREE claims have strictly positive mass at BOTH `0` and `1`. -/
abbrev PMF3.AllMarginalsNonDegenerate (p : PMF3) : Prop :=
  Q.ltQ qZero (p.margA 0) ∧ Q.ltQ qZero (p.margA 1) ∧
  Q.ltQ qZero (p.margB 0) ∧ Q.ltQ qZero (p.margB 1) ∧
  Q.ltQ qZero (p.margC 0) ∧ Q.ltQ qZero (p.margC 1)

/-- Strict full-support predicate: EVERY ONE of the 8 corners of `{0,1}³` has strictly positive mass. -/
abbrev PMF3.StrictFullSupport (p : PMF3) : Prop :=
  Q.ltQ qZero p.w000 ∧ Q.ltQ qZero p.w001 ∧
  Q.ltQ qZero p.w010 ∧ Q.ltQ qZero p.w011 ∧
  Q.ltQ qZero p.w100 ∧ Q.ltQ qZero p.w101 ∧
  Q.ltQ qZero p.w110 ∧ Q.ltQ qZero p.w111

/-- Helper: exact sum `∑_{k=0}^{m-1} f k` in `Q`. -/
def sumQ (m : Nat) (f : Nat → Q) : Q :=
  (List.range m).foldl (fun acc k => qAdd acc (f k)) qZero

/-- Structural prefix builder for `OMA.S_mo_217457.seq`:
`seqRevPrefix s force u0 u1 u2 m` computes the reversed list `[u_{m+2}, u_{m+1}, ..., u_0]`
of length `m + 3` by pure structural recursion on `m : Nat` (so kernel `decide` evaluates
in linear-quadratic time with zero well-founded recursion barriers!). -/
def seqRevPrefix (s force : Nat → Q) (u0 u1 u2 : Q) : Nat → List Q
  | 0 => [u2, u1, u0]
  | n + 1 =>
    let prev := seqRevPrefix s force u0 u1 u2 n
    -- In `prev` (length `n + 3`), index `0` is `u_{n+2}`, index `k` is `u_{n+2-k}`, and index `2` is `u_n`!
    let un := prev.getD 2 qZero
    let conv := sumQ (n + 2) (fun k => qMul (s (k + 1)) (prev.getD k qZero))
    let un3 := qDiv (qSub (qAdd un (force (n + 3))) conv) (s 0)
    un3 :: prev

/-- Exact `n`-th term of the `OMA.S_mo_217457.seq` recurrence via structural prefix indexing. -/
def seqQ (s force : Nat → Q) (u0 u1 u2 : Q) : Nat → Q
  | 0 => u0
  | 1 => u1
  | 2 => u2
  | n + 3 => (seqRevPrefix s force u0 u1 u2 (n + 1)).getD 0 qZero

private theorem seqRevPrefix_length (s force : Nat → Q) (u0 u1 u2 : Q) (m : Nat) :
    (seqRevPrefix s force u0 u1 u2 m).length = m + 3 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [seqRevPrefix, List.length_cons, ih]

private theorem seqRevPrefix_getD (s force : Nat → Q) (u0 u1 u2 : Q) (m k : Nat) (hk : k ≤ m + 2) :
    (seqRevPrefix s force u0 u1 u2 m).getD k qZero = seqQ s force u0 u1 u2 (m + 2 - k) := by
  induction m generalizing k with
  | zero =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 => omega
  | succ r ih =>
    match k with
    | 0 =>
      have hidx : r + 1 + 2 - 0 = r + 3 := by omega
      rw [hidx]; rfl
    | k' + 1 =>
      have hsub : r + 1 + 2 - (k' + 1) = r + 2 - k' := by omega
      rw [hsub]
      simp only [seqRevPrefix, List.getD_cons_succ]
      exact ih k' (by omega)

/-- **Exact Recurrence Fidelity Theorem (`∀ n : Nat`):**
`seqQ` satisfies the EXACT literal recurrence equation of `OMA.S_mo_217457.seq`:
`seqQ (n + 3) = (seqQ n + force (n + 3) - ∑_{k=0}^{n+1} s (k + 1) * seqQ (n + 2 - k)) / s 0`! -/
theorem seqQ_literal_recurrence (s force : Nat → Q) (u0 u1 u2 : Q) (n : Nat) :
    seqQ s force u0 u1 u2 (n + 3) =
      qDiv (qSub (qAdd (seqQ s force u0 u1 u2 n) (force (n + 3)))
                 (sumQ (n + 2) (fun k => qMul (s (k + 1)) (seqQ s force u0 u1 u2 (n + 2 - k)))))
           (s 0) := by
  conv => lhs; unfold seqQ seqRevPrefix
  simp only [List.getD_cons_zero]
  have h2 : (seqRevPrefix s force u0 u1 u2 n).getD 2 qZero = seqQ s force u0 u1 u2 n := by
    have := seqRevPrefix_getD s force u0 u1 u2 n 2 (by omega)
    simpa [Nat.add_sub_cancel] using this
  rw [h2]
  congr 2
  unfold sumQ
  have hfold : ∀ (l : List Nat) (f g : Nat → Q) (init : Q),
      (∀ x ∈ l, f x = g x) →
      l.foldl (fun acc x => qAdd acc (f x)) init = l.foldl (fun acc x => qAdd acc (g x)) init := by
    intro l f g init hfg
    induction l generalizing init with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [hfg x (by simp)]
      exact ih (qAdd init (g x)) (fun y hy => hfg y (by simp [hy]))
  apply hfold
  intro k hk
  have hkl : k < n + 2 := List.mem_range.mp hk
  rw [seqRevPrefix_getD s force u0 u1 u2 n k (by omega)]

/-- Exact literal `alpha` from `OMA.S_mo_217457.alpha`. -/
def alphaQ (p : PMF3) : Nat → Q :=
  seqQ p.totalDist
    (fun n => qNeg (p.margA (n - 2)))
    qOne
    qZero
    (qDiv (qNeg qOne) (qMul (p.margB 0) (p.margC 0)))

/-- Exact literal `beta` from `OMA.S_mo_217457.beta`. -/
def betaQ (p : PMF3) : Nat → Q :=
  seqQ p.totalDist
    (fun n =>
      qAdd (qMul (qNeg (p.margA (n - 2))) (p.margC 0))
           (qMul (p.margC 0) (sumQ n (fun k => qMul (p.margA k) (p.margB (n - 1 - k))))))
    qZero
    qOne
    (qSub (qDiv (qNeg (p.margC 1)) (p.margC 0)) (qDiv qOne (p.margB 0)))

/-- Exact literal `detAt` from `OMA.S_mo_217457.detAt`. -/
def detAtQ (p : PMF3) (h n : Nat) : Q :=
  qSub (qMul (alphaQ p n) (betaQ p (n + h))) (qMul (betaQ p n) (alphaQ p (n + h)))

/-- **LTS Degenerate Witness (`proofs/mo-217457.lean` on `main`):**
`Bernoulli(1/2) × {0} × {0}` — claims 2 and 3 are identically zero! -/
def pmfLTSDegenerate : PMF3 :=
  { w000 := mkQ 1 2, w001 := qZero, w010 := qZero, w011 := qZero,
    w100 := mkQ 1 2, w101 := qZero, w110 := qZero, w111 := qZero }

/-- **Non-Degenerate Comonotonic Counterexample `W₁`:**
`P(0,0,0) = 1/2, P(1,1,1) = 1/2`; EVERY marginal is strictly `Bernoulli(1/2)`. -/
def pmfComonotonic : PMF3 :=
  { w000 := mkQ 1 2, w001 := qZero, w010 := qZero, w011 := qZero,
    w100 := qZero, w101 := qZero, w110 := qZero, w111 := mkQ 1 2 }

/-- **Strict Full-Support 8-Corner Counterexample `W₂`:**
`P(0,0,0) = P(1,1,1) = 7/16`, and EVERY OTHER corner of `{0,1}³` has strictly positive mass `1/48`.
Every marginal is strictly `Bernoulli(1/2)`! -/
def pmfFullSupport : PMF3 :=
  { w000 := mkQ 7 16, w001 := mkQ 1 48, w010 := mkQ 1 48, w011 := mkQ 1 48,
    w100 := mkQ 1 48, w101 := mkQ 1 48, w110 := mkQ 1 48, w111 := mkQ 7 16 }

/-- **Erratum E2 Witness Audit (`pmfLTSDegenerate`):**
Certifies that the LTS witness on `main` has degenerate marginals `P(B = 1) = 0, P(C = 1) = 0`,
and achieves only boundary equality `D₁(0) = D₁(1) = 1` (weak monotonicity NOT refuted at `n = 0`). -/
theorem mo217457_lts_witness_is_degenerate :
    pmfLTSDegenerate.IsValid ∧
    Q.eqQ (pmfLTSDegenerate.margB 1) qZero ∧
    Q.eqQ (pmfLTSDegenerate.margC 1) qZero ∧
    Q.eqQ (detAtQ pmfLTSDegenerate 1 0) qOne ∧
    Q.eqQ (detAtQ pmfLTSDegenerate 1 1) qOne := by
  decide

/-- **Theorem E2-A (Strict Non-Degenerate Refutation of Even WEAK Monotonicity):**
On `W₁` (`P(0,0,0) = P(1,1,1) = 1/2`), all three marginals are strictly `Bernoulli(1/2)`, yet:
- `D₁(0) = 1, D₁(1) = 4, D₁(2) = 4, D₁(3) = 1`, so **`D₁(3) < D₁(2)`** strictly drops!
- `D₂(0) = -3, D₂(1) = -1`, so **`D₂(0) < D₂(1)`** strictly increases! -/
theorem mo217457_comonotonic_strict_refutation :
    pmfComonotonic.IsValid ∧
    pmfComonotonic.AllMarginalsNonDegenerate ∧
    Q.eqQ (detAtQ pmfComonotonic 1 0) (mkQ 1 1) ∧
    Q.eqQ (detAtQ pmfComonotonic 1 1) (mkQ 4 1) ∧
    Q.eqQ (detAtQ pmfComonotonic 1 2) (mkQ 4 1) ∧
    Q.eqQ (detAtQ pmfComonotonic 1 3) (mkQ 1 1) ∧
    Q.ltQ (detAtQ pmfComonotonic 1 3) (detAtQ pmfComonotonic 1 2) ∧
    Q.eqQ (detAtQ pmfComonotonic 2 0) (mkQ (-3) 1) ∧
    Q.eqQ (detAtQ pmfComonotonic 2 1) (mkQ (-1) 1) ∧
    Q.ltQ (detAtQ pmfComonotonic 2 0) (detAtQ pmfComonotonic 2 1) := by
  decide

/-- **Theorem E2-B (Strict Full-Support 8-Corner Positive Refutation of Even WEAK Monotonicity):**
On `W₂` (`P(0,0,0) = P(1,1,1) = 7/16`, other 6 corners `1/48 > 0`), EVERY corner of `{0,1}³`
has strictly positive probability AND every marginal is `Bernoulli(1/2)`, yet:
- `D₁(2) = 36/7`, `D₁(3) = 144/49`, so **`D₁(3) < D₁(2)`** strictly drops!
- `D₂(0) = -3`, `D₂(1) = -12/7`, so **`D₂(0) < D₂(1)`** strictly increases! -/
theorem mo217457_full_support_strict_refutation :
    pmfFullSupport.IsValid ∧
    pmfFullSupport.StrictFullSupport ∧
    pmfFullSupport.AllMarginalsNonDegenerate ∧
    Q.eqQ (detAtQ pmfFullSupport 1 2) (mkQ 36 7) ∧
    Q.eqQ (detAtQ pmfFullSupport 1 3) (mkQ 144 49) ∧
    Q.ltQ (detAtQ pmfFullSupport 1 3) (detAtQ pmfFullSupport 1 2) ∧
    Q.eqQ (detAtQ pmfFullSupport 2 0) (mkQ (-3) 1) ∧
    Q.eqQ (detAtQ pmfFullSupport 2 1) (mkQ (-12) 7) ∧
    Q.ltQ (detAtQ pmfFullSupport 2 0) (detAtQ pmfFullSupport 2 1) := by
  decide

/-!
## Part 2: Erratum E10 (`arxiv-2603.18243`) — Exact Block-Density Convergence Obstruction
-/

/-- Exact count of elements `i < n` with `P (i + 2) = true`, matching `OMA.S_arxiv_2603_18243.blockCount`. -/
def blockCount (P : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).countP (fun i => P (i + 2))

private theorem blockCount_split (P : Nat → Bool) (m k : Nat)
    (hblock : ∀ j : Nat, j < k → P (m + j + 2) = true) :
    blockCount P (m + k) = blockCount P m + k := by
  unfold blockCount
  induction k with
  | zero => simp
  | succ r ih =>
    have hadd : m + (r + 1) = (m + r) + 1 := by omega
    rw [hadd, List.range_succ, List.countP_append, ih (fun j hj => hblock j (by omega))]
    have hr := hblock r (Nat.lt_succ_self r)
    simp [hr]; omega

/-- **Theorem E10 (Exact Universal Block-Density Limit Obstruction):**
Suppose a predicate `P : Nat → Bool` (such as Hyman's `persistent N` for ANY fixed sample depth `N`)
holds throughout a contiguous block `[m + 2, m + k + 1]` of relative length `k * q ≥ p * m`
(`p, q > 0`, modeling `k / m ≥ δ = p/q > 0`).
Then for ANY target density `L = a / b` (`0 ≤ a < b`) and ANY tolerance `ε = eNum / eDen > 0`
satisfying the explicit strict bound `eNum * b * (2 * q + p) < eDen * (b - a) * p`,
it is **IMPOSSIBLE** for the running density `blockCount P n / n` to lie inside `[L - ε, L + ε]`
at BOTH `n = m` and `n = m + k`! -/
theorem fixed_cutoff_block_density_obstruction
    (P : Nat → Bool) (m k p q a b eNum eDen : Nat)
    (hm : 0 < m) (_hq : 0 < q) (_hb : 0 < b) (hab : a < b) (_heDen : 0 < eDen)
    (hwidth : p * m ≤ k * q)
    (hblock : ∀ j : Nat, j < k → P (m + j + 2) = true)
    (heps_small : eNum * b * (2 * q + p) < eDen * (b - a) * p)
    (hlo_m : a * eDen * m ≤ blockCount P m * b * eDen + eNum * b * m)
    (hhi_mk : blockCount P (m + k) * b * eDen ≤ (a * eDen + eNum * b) * (m + k)) :
    False := by
  have hcnt := blockCount_split P m k hblock
  rw [hcnt] at hhi_mk
  have hcomb : k * (b - a) * eDen ≤ eNum * b * (2 * m + k) := by
    have h1 : a * eDen * m + k * b * eDen ≤
        (blockCount P m + k) * b * eDen + eNum * b * m := by
      have : (blockCount P m + k) * b * eDen =
          blockCount P m * b * eDen + k * b * eDen := by grind
      omega
    have h2 : a * eDen * m + k * b * eDen ≤
        (a * eDen + eNum * b) * (m + k) + eNum * b * m := by omega
    have h3 : (a * eDen + eNum * b) * (m + k) + eNum * b * m =
        a * eDen * m + a * eDen * k + eNum * b * (2 * m + k) := by grind
    have h4 : k * b * eDen = k * (b - a) * eDen + a * eDen * k := by
      have hba : (b - a) + a = b := by omega
      have : k * ((b - a) + a) * eDen = k * (b - a) * eDen + a * eDen * k := by grind
      rwa [hba] at this
    omega
  have hp_pos : 0 < p := by
    by_cases hp0 : p = 0
    · subst hp0; simp at heps_small
    · omega
  have hk_pos : 0 < k := by
    by_cases hk0 : k = 0
    · subst hk0
      have : 0 < p * m := Nat.mul_pos hp_pos hm
      simp at hwidth
      omega
    · omega
  have hlhs : k * (eDen * (b - a) * p) = p * (k * (b - a) * eDen) := by grind
  have hrhs1 : p * (eNum * b * (2 * m + k)) = eNum * b * (2 * (p * m) + p * k) := by grind
  have hrhs2 : eNum * b * (2 * (p * m) + p * k) ≤ eNum * b * (2 * (k * q) + p * k) := by
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul_left 2 hwidth
  have hrhs3 : eNum * b * (2 * (k * q) + p * k) = k * (eNum * b * (2 * q + p)) := by grind
  have hmul_le : k * (eDen * (b - a) * p) ≤ k * (eNum * b * (2 * q + p)) := by
    have hstep : p * (k * (b - a) * eDen) ≤ p * (eNum * b * (2 * m + k)) :=
      Nat.mul_le_mul_left p hcomb
    omega
  have hstrict : k * (eNum * b * (2 * q + p)) < k * (eDen * (b - a) * p) :=
    Nat.mul_lt_mul_of_pos_left heps_small hk_pos
  omega

/-- Concrete instantiation for `L = 1/12` (`a = 1, b = 12`) and `δ = 1/100000` (`p = 1, q = 100000`):
any fixed-cutoff tolerance `ε = 1 / 250000` is strictly impossible! -/
theorem hyman_1_over_12_fixed_cutoff_impossible_epsilon :
    1 * 12 * (2 * 100000 + 1) < 250000 * (12 - 1) * 1 := by
  decide

/-!
## Part 3: Erratum E11 (`tools/lint.py` V1) — Formal Verifier Soundness Separation Theorem
-/

/-- Abstract finite declaration dependency graph of a Lean submission file. -/
structure ModuleGraph where
  n : Nat
  answerId : Nat
  refs : Nat → List Nat
  isBanned : Nat → Bool

/-- **Vulnerable LTS Verifier (`tools/lint.py` L429–440 model):**
Checks ONLY `OMA.answer`'s own body, missing helper-indirection chains `OMA.answer → helper → banned`! -/
def bodyOnlyLint (G : ModuleGraph) : Bool :=
  !(G.isBanned G.answerId)

/-- Inductive definition of transitive dependency from declaration `u` to a banned symbol. -/
inductive ReachesBanned (G : ModuleGraph) : Nat → Prop
  | direct (u : Nat) (hb : G.isBanned u = true) : ReachesBanned G u
  | step (u v : Nat) (hmem : v ∈ G.refs u) (hv : ReachesBanned G v) : ReachesBanned G u

/-- Bounded-depth transitive checker (depth `d`). -/
def reachesBannedWithin (G : ModuleGraph) : Nat → Nat → Bool
  | 0, u => G.isBanned u
  | d + 1, u => G.isBanned u || (G.refs u).any (fun v => reachesBannedWithin G d v)

/-- **Hardened Transitive Verifier (our patch model):**
Rejects `G` iff `G.answerId` reaches a banned symbol within `d` hops. -/
def transitiveLint (G : ModuleGraph) (d : Nat) : Bool :=
  !(reachesBannedWithin G d G.answerId)

/-- Explicit 2-declaration helper-indirection exploit module:
- Decl `0` (`private noncomputable def helper`): calls `sInf` (`isBanned 0 = true`).
- Decl `1` (`noncomputable def OMA.answer`): body is just `helper` (`isBanned 1 = false`, `refs 1 = [0]`). -/
def helperBypassGraph : ModuleGraph :=
  { n := 2
    answerId := 1
    refs := fun i => if i = 1 then [0] else []
    isBanned := fun i => decide (i = 0) }

/-- **Theorem E11-A (Live LTS `lint.py` V1 Unsoundness):**
`bodyOnlyLint` returns `true` (ACCEPTS!) on `helperBypassGraph` even though `OMA.answer`
transitively invokes a banned non-constructive choice symbol (`ReachesBanned`), whereas
`transitiveLint` at depth `1` rejects it! -/
theorem verifier_body_only_bypass_exists :
    bodyOnlyLint helperBypassGraph = true ∧
    ReachesBanned helperBypassGraph helperBypassGraph.answerId ∧
    transitiveLint helperBypassGraph 1 = false := by
  refine ⟨by decide, ?_, by decide⟩
  exact ReachesBanned.step 1 0 (by simp [helperBypassGraph])
    (ReachesBanned.direct 0 (by decide))

/-- **Theorem E11-B (Soundness of `reachesBannedWithin`):**
If `reachesBannedWithin G d u = true`, then `ReachesBanned G u` genuinely holds (zero false positives!). -/
theorem reachesBannedWithin_sound (G : ModuleGraph) (d u : Nat)
    (h : reachesBannedWithin G d u = true) :
    ReachesBanned G u := by
  induction d generalizing u with
  | zero =>
    exact ReachesBanned.direct u h
  | succ k ih =>
    unfold reachesBannedWithin at h
    cases hb : G.isBanned u with
    | true => exact ReachesBanned.direct u hb
    | false =>
      simp only [hb, Bool.false_or, List.any_eq_true] at h
      rcases h with ⟨v, hv_mem, hv_reach⟩
      exact ReachesBanned.step u v hv_mem (ih v hv_reach)

/-- **Theorem E11-C (Bounded Completeness of `transitiveLint`):**
Every dependency chain of length `≤ d` from `u` to a banned symbol is caught by `reachesBannedWithin G d u`! -/
inductive ReachesBannedLen (G : ModuleGraph) : Nat → Nat → Prop
  | direct (u : Nat) (hb : G.isBanned u = true) : ReachesBannedLen G 0 u
  | step (k u v : Nat) (hmem : v ∈ G.refs u) (hv : ReachesBannedLen G k v) :
      ReachesBannedLen G (k + 1) u

private theorem reachesBannedWithin_mono (G : ModuleGraph) {d1 d2 u : Nat}
    (hle : d1 ≤ d2) (h : reachesBannedWithin G d1 u = true) :
    reachesBannedWithin G d2 u = true := by
  induction d1 generalizing d2 u with
  | zero =>
    cases d2 with
    | zero => exact h
    | succ k => unfold reachesBannedWithin at h ⊢; rw [h]; rfl
  | succ m ih =>
    cases d2 with
    | zero => omega
    | succ k =>
      unfold reachesBannedWithin at h ⊢
      cases hb : G.isBanned u with
      | true => simp
      | false =>
        simp only [hb, Bool.false_or, List.any_eq_true] at h ⊢
        rcases h with ⟨v, hv_mem, hv_reach⟩
        exact ⟨v, hv_mem, ih (by omega) hv_reach⟩

private theorem reachesBannedWithin_exact (G : ModuleGraph) {k u : Nat}
    (hreach : ReachesBannedLen G k u) :
    reachesBannedWithin G k u = true := by
  induction hreach with
  | direct u hb => exact hb
  | step m u v hmem _ ih =>
    unfold reachesBannedWithin
    cases hb : G.isBanned u with
    | true => simp
    | false =>
      simp only [Bool.false_or, List.any_eq_true]
      exact ⟨v, hmem, ih⟩

theorem transitiveLint_catches_all_chains_up_to_depth (G : ModuleGraph) {k d u : Nat}
    (hkd : k ≤ d) (hreach : ReachesBannedLen G k u) :
    reachesBannedWithin G d u = true :=
  reachesBannedWithin_mono G hkd (reachesBannedWithin_exact G hreach)

end LtsErrata.NonDegenerateInsuranceAndVerifier
