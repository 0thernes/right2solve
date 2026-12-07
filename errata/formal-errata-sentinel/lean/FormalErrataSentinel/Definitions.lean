module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Formal Errata Sentinel — Canonical Definitions (`Definitions.lean`)

Pure zero-Mathlib definitions imported by `Challenge.lean` (zero proofs, zero `sorry`)
and discharged by `FormalErrataSentinel.*` and `Solution.lean` under strict
`autoImplicit = false`, `relaxedAutoImplicit = false`, and zero `Classical.choice`
(`["propext", "Quot.sound"]` only).

Domains formalized:
1. Finite-state Lean 4 lexical automata (`ltsStripComments` vs `fixedStripComments`
   modeling `lefttosolve2/open-math-agents/tools/lint.py#L184-L225`).
2. Unconstrained `Prop`-field & functor caricatures (`wpc-hilbert-twelfth-problem`,
   `wpc-final-state-conjecture`, `wp-bost-conjecture`).
3. Strongly connected digraph block-Laplacian `M(A) = [[B - A, -A], [A - B, D]]`
   and exact integer algebraic Hurwitz stability (`mo-107437`).
4. Finite-field symmetric `2 x 2` trace-rank counts `|S_a(2, t, F_p)|` and
   quadratic-reciprocity dichotomy (`mo-298064`).
5. Non-degenerate resolvers for `mo-331165`, `mo-217457`, `wp-holyhedron`, and
   pinned `2026-12-06` LTS ledger conservation.
-/

namespace FormalErrataSentinel

@[expose] public section

/-! ## Section 1: Finite-State Lean 4 Lexical Automata (`ERR-01` / `ERR-02`) -/

/-- Scan a guillemet identifier `«...»` after its opening `«` (unpatched `lint.py` behavior). -/
def scanGuillemet (acc : List Char) : List Char → List Char × List Char × Bool
  | [] => (acc.reverse, [], false)
  | '»' :: rest => (('»' :: acc).reverse, rest, true)
  | c :: rest => scanGuillemet (c :: acc) rest

/-- Scan a double-quoted string `"..."` with `\` escapes after its opening `"`. -/
def scanString (acc : List Char) : List Char → List Char × List Char × Bool
  | [] => (acc.reverse, [], false)
  | '\\' :: c :: rest => scanString (c :: '\\' :: acc) rest
  | '\\' :: [] => (('\\' :: acc).reverse, [], false)
  | '"' :: rest => (('"' :: acc).reverse, rest, true)
  | c :: rest => scanString (c :: acc) rest

/-- Skip until the end of a `--` line comment (leaving `\n` in the stream). -/
def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => '\n' :: rest
  | _ :: rest => skipLineComment rest

/-- Exact fuel-indexed model of `lefttosolve2/open-math-agents/tools/lint.py:184-225`
(`strip_comments`), which parses `«...»`, `"..."`, `--`, and nested `/- ... -/`
but omits Lean 4 character literals `'c'`. Returns `(stripped_code, ok_flag)`. -/
def ltsStripLoop : Nat → Nat → List Char → List Char → List Char × Bool
  | 0, depth, _, acc => (acc.reverse, depth == 0)
  | _ + 1, depth, [], acc => (acc.reverse, depth == 0)
  | fuel + 1, 0, c :: rest, acc =>
      if c = '«' then
        let (tok, rem, ok) := scanGuillemet ['«'] rest
        if ok then ltsStripLoop fuel 0 rem (tok.reverse ++ acc)
        else (acc.reverse, false)
      else if c = '"' then
        let (tok, rem, ok) := scanString ['"'] rest
        if ok then ltsStripLoop fuel 0 rem (tok.reverse ++ acc)
        else (acc.reverse, false)
      else if c = '-' then
        match rest with
        | '-' :: rest2 => ltsStripLoop fuel 0 (skipLineComment rest2) acc
        | _ => ltsStripLoop fuel 0 rest (c :: acc)
      else if c = '/' then
        match rest with
        | '-' :: rest2 => ltsStripLoop fuel 1 rest2 acc
        | _ => ltsStripLoop fuel 0 rest (c :: acc)
      else
        ltsStripLoop fuel 0 rest (c :: acc)
  | fuel + 1, depth + 1, c :: rest, acc =>
      if c = '/' then
        match rest with
        | '-' :: rest2 => ltsStripLoop fuel (depth + 2) rest2 acc
        | _ => ltsStripLoop fuel (depth + 1) rest acc
      else if c = '-' then
        match rest with
        | '/' :: rest2 => ltsStripLoop fuel depth rest2 acc
        | _ => ltsStripLoop fuel (depth + 1) rest acc
      else
        ltsStripLoop fuel (depth + 1) rest acc

def ltsStripComments (s : List Char) : List Char × Bool :=
  ltsStripLoop (s.length + 1) 0 s []

/-- Lean 4 character literal scanner after the opening `'`. Recognizes `'c'` (`c ≠ '\'' ∧ c ≠ '\\'`)
and escaped char literals `'\\x'` (such as `'\''`, `'\\'`, `'\n'`). -/
def scanCharLit : List Char → Option (List Char × List Char)
  | '\\' :: c :: '\'' :: rest => some (['\'', '\\', c, '\''], rest)
  | c :: '\'' :: rest =>
      if c != '\'' && c != '\\' && c != '\n' then some (['\'', c, '\''], rest) else none
  | _ => none

/-- Patched 6-state Lean 4 comment stripper (`L_fixed`) that handles character literals `'c'`
before guillemets, strings, and comment delimiters. Returns `(stripped_code, ok_flag)`. -/
def fixedStripLoop : Nat → Nat → List Char → List Char → List Char × Bool
  | 0, depth, _, acc => (acc.reverse, depth == 0)
  | _ + 1, depth, [], acc => (acc.reverse, depth == 0)
  | fuel + 1, 0, c :: rest, acc =>
      if c = '\'' then
        match scanCharLit rest with
        | some (tok, rem) => fixedStripLoop fuel 0 rem (tok.reverse ++ acc)
        | none => fixedStripLoop fuel 0 rest ('\'' :: acc)
      else if c = '«' then
        let (tok, rem, ok) := scanGuillemet ['«'] rest
        if ok then fixedStripLoop fuel 0 rem (tok.reverse ++ acc)
        else (acc.reverse, false)
      else if c = '"' then
        let (tok, rem, ok) := scanString ['"'] rest
        if ok then fixedStripLoop fuel 0 rem (tok.reverse ++ acc)
        else (acc.reverse, false)
      else if c = '-' then
        match rest with
        | '-' :: rest2 => fixedStripLoop fuel 0 (skipLineComment rest2) acc
        | _ => fixedStripLoop fuel 0 rest (c :: acc)
      else if c = '/' then
        match rest with
        | '-' :: rest2 => fixedStripLoop fuel 1 rest2 acc
        | _ => fixedStripLoop fuel 0 rest (c :: acc)
      else
        fixedStripLoop fuel 0 rest (c :: acc)
  | fuel + 1, depth + 1, c :: rest, acc =>
      if c = '/' then
        match rest with
        | '-' :: rest2 => fixedStripLoop fuel (depth + 2) rest2 acc
        | _ => fixedStripLoop fuel (depth + 1) rest acc
      else if c = '-' then
        match rest with
        | '/' :: rest2 => fixedStripLoop fuel depth rest2 acc
        | _ => fixedStripLoop fuel (depth + 1) rest acc
      else
        fixedStripLoop fuel (depth + 1) rest acc

def fixedStripComments (s : List Char) : List Char × Bool :=
  fixedStripLoop (s.length + 1) 0 s []

/-- Containment of a contiguous sublist (used to check whether a banned keyword survives stripping). -/
def containsSublist {α : Type} [BEq α] (needle haystack : List α) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: tl => (haystack.take needle.length == needle) || containsSublist needle tl

/-- Abstract lexical desync witness input: declares `Char` literal `'«'`, closes the fake
guillemet inside a Lean `--` line comment while opening `/-`, inserts an arbitrary active
Lean payload, and closes the fake block comment inside `-- -/`. -/
def desyncPrefix : List Char :=
  ['d', 'e', 'f', ' ', 'c', ' ', ':', ' ', 'C', 'h', 'a', 'r', ' ', ':', '=', ' ',
   '\'', '«', '\'', ' ', '-', '-', ' ', '»', ' ', '/', '-', '\n']

def desyncSuffix : List Char :=
  ['\n', '-', '-', ' ', '-', '/', '\n']

/-- Constant output produced by unpatched `ltsStripComments (wrapDesync payload)` for every plain payload. -/
def ltsDesyncOut : List Char :=
  ['d', 'e', 'f', ' ', 'c', ' ', ':', ' ', 'C', 'h', 'a', 'r', ' ', ':', '=', ' ',
   '\'', '«', '\'', ' ', '-', '-', ' ', '»', ' ', '\n']

/-- Prefix emitted by patched `fixedStripComments (wrapDesync payload)` immediately before `payload`. -/
def fixedDesyncOutPrefix : List Char :=
  ['d', 'e', 'f', ' ', 'c', ' ', ':', ' ', 'C', 'h', 'a', 'r', ' ', ':', '=', ' ',
   '\'', '«', '\'', ' ', '\n']

/-- Forbidden keyword `"axiom"` as a pure `List Char` (avoids UTF-8 `String.toList` axioms). -/
def axiomKeyword : List Char := ['a', 'x', 'i', 'o', 'm']

/-- Concrete forbidden Lean payload `"axiom bogus : False"` as a pure `List Char`. -/
def axiomPayload : List Char :=
  ['a', 'x', 'i', 'o', 'm', ' ', 'b', 'o', 'g', 'u', 's', ' ', ':', ' ', 'F', 'a', 'l', 's', 'e']

/-- Concrete char-literal sample `"def q := '\"'\nok"` as a pure `List Char`. -/
def quoteCharSample : List Char :=
  ['d', 'e', 'f', ' ', 'q', ' ', ':', '=', ' ', '\'', '"', '\'', '\n', 'o', 'k']

/-- Premature block-comment terminator followed by `axiom exposed : False` as a pure `List Char`. -/
def prematureClosePayload : List Char :=
  ['-', '/', ' ', 'a', 'x', 'i', 'o', 'm', ' ', 'e', 'x', 'p', 'o', 's', 'e', 'd', ' ', ':', ' ', 'F', 'a', 'l', 's', 'e']

def wrapDesync (payload : List Char) : List Char :=
  desyncPrefix ++ payload ++ desyncSuffix

/-- Predicate asserting a payload contains no comment delimiters, quotes, guillemets, or
apostrophes (e.g. `axiom bogus : False` or `sorry`). -/
def IsPlainCode (cs : List Char) : Prop :=
  ∀ c ∈ cs, c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ '«' ∧ c ≠ '»' ∧ c ≠ '/' ∧ c ≠ '-'

/-! ## Section 2: Unconstrained `Prop`-Field & Functor Caricatures (`ERR-07`..`ERR-09`) -/

/-- Exact structural mirror of `OMA.S_wpc_hilbert_twelfth_problem.AnalyticGenerator`. -/
structure AnalyticGeneratorStub (α : Type) where
  f : α → α
  isAnalyticOnDomain : Prop
  specialValuesGenerateAllAbelianExtensions : Prop

/-- Exact structural mirror of `OMA.S_wpc_final_state_conjecture.PhysicalModel`. -/
structure PhysicalModelStub (State : Type) where
  Data : Type
  isGeneric : Data → Prop
  isAsymptoticallyFlat : Data → Prop
  isVacuum : Data → Prop
  evolvesTo : Data → State → Prop

/-- Exact structural mirror of `OMA.S_wp_bost_conjecture.EquivariantHomologyTheory`
(functorial on `Type` without homotopy, excision, or `l^1(G)` K-theory constraints). -/
structure FunctorStub where
  obj : Type → Type
  map : {X Y : Type} → (X → Y) → obj X → obj Y
  map_id : ∀ X (x : obj X), map (fun a : X => a) x = x
  map_comp : ∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) (x : obj X),
    map (fun a => g (f a)) x = map g (map f x)

/-! ## Section 3: Digraph Block-Laplacian `M(A)` & Exact Algebraic Stability (`ERR-03` / `mo-107437`) -/

/-- Square integer matrix of dimension `m x m`. -/
abbrev IntMat (m : Nat) := Fin m → Fin m → Int

/-- Simple adjacency matrix on `n` vertices (`A i j = true` means directed arc `j → i`). -/
abbrev AdjMat (n : Nat) := Fin n → Fin n → Bool

/-- Directed `k`-cycle `C_k` (`k ≥ 2`): arc `j → (j + 1) mod k`, so `A i j = true` iff `i = (j + 1) mod k`. -/
def cycleAdj (k : Nat) : AdjMat k :=
  fun i j => decide (i.val = (j.val + 1) % k)

/-- Row sum `b_i = ∑_j A_{i,j}` and column sum `d_i = ∑_j A_{j,i}` as integers. -/
def rowSum {n : Nat} (A : AdjMat n) (i : Fin n) : Int :=
  (List.finRange n).foldl (fun acc j => if A i j then acc + 1 else acc) 0

def colSum {n : Nat} (A : AdjMat n) (i : Fin n) : Int :=
  (List.finRange n).foldl (fun acc j => if A j i then acc + 1 else acc) 0

/-- Exact `2n x 2n` integer block matrix `M(A) = [[B - A, -A], [A - B, D]]` from MathOverflow 107437. -/
def blockM {n : Nat} (A : AdjMat n) : IntMat (2 * n) :=
  fun r c =>
    if hr : r.val < n then
      let i : Fin n := ⟨r.val, hr⟩
      if hc : c.val < n then
        let j : Fin n := ⟨c.val, hc⟩
        (if i = j then rowSum A i else 0) - (if A i j then 1 else 0)
      else
        let j : Fin n := ⟨c.val - n, by omega⟩
        if A i j then (-1 : Int) else 0
    else
      let i : Fin n := ⟨r.val - n, by omega⟩
      if hc : c.val < n then
        let j : Fin n := ⟨c.val, hc⟩
        (if A i j then 1 else 0) - (if i = j then rowSum A i else 0)
      else
        let j : Fin n := ⟨c.val - n, by omega⟩
        if i = j then colSum A i else 0

/-- Integer matrix-vector multiplication. -/
def matVec {m : Nat} (M : IntMat m) (v : Fin m → Int) : Fin m → Int :=
  fun r => (List.finRange m).foldl (fun acc c => acc + M r c * v c) 0

/-- Exact Gaussian-integer pair `(re, im) ∈ ℤ[i]` for certifying pure imaginary eigenvalues (`C_4`). -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def matVecGauss {m : Nat} (M : IntMat m) (v : Fin m → GaussInt) : Fin m → GaussInt :=
  fun r =>
    (List.finRange m).foldl
      (fun acc c => ⟨acc.re + M r c * (v c).re, acc.im + M r c * (v c).im⟩)
      ⟨0, 0⟩

/-- Exact algebraic Routh-Hurwitz stability polynomial on the unit circle `ω = c + i s`, `c^2 + s^2 = 1`
(homogenized with integer denominator `den > 0`, where `cos θ = c / den`):
for `λ^2 - (2 - ω) λ + (1 - ω)^2 = 0`, the real part of the crossing condition factors as
`2 c (2 (c - den)^2 + den^2)` with strictly positive second factor! -/
def cycleHurwitzNum (c den : Int) : Int :=
  2 * c * (2 * (c - den) * (c - den) + den * den)

/-- Exact count of strictly unstable (open left half-plane, `Re λ < 0`) eigenvalues of `M(C_k)`:
those `j ∈ {1, ..., k-1}` with `cos(2πj/k) > 0`, i.e., `4*j < k` or `4*j > 3*k`. -/
def cycleUnstableCount (k : Nat) : Nat :=
  ((List.range k).filter fun j => j > 0 && (4 * j < k || 4 * j > 3 * k)).length

/-- Exact integer vector `v6 ∈ ℤ^{12}` in the `ω = e^{±iπ/3}` eigenspace of `M(C_6)`.
On `C_6`, `A` satisfies `A^2 - A + I = 0` on `span(v6_top, v6_bot)` where `v6_top = (1, 1, 0, -1, -1, 0)`! -/
def c6WitnessVec : Fin 12 → Int := fun i =>
  match i.val with
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0
  | _ => 0

/-- Exact `C_4` eigenvector `v4 ∈ ℤ[i]^8` for eigenvalue `λ = +i`:
`M(C_4) v4 = i v4`! On `ω = -i` (`x_j = i^j`, so `A x = -i x`), `M(-i) = [[1+i, i], [-i-1, 1]]`:
setting `y = i x` (`y_j = i^{j+1}`) gives `(1+i)x + i(ix) = i x` and `(-i-1)x + i x = -x = i y`! -/
def c4EigenVec : Fin 8 → GaussInt := fun r =>
  match r.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨0, -1⟩
  | 4 => ⟨0, 1⟩
  | 5 => ⟨-1, 0⟩
  | 6 => ⟨0, -1⟩
  | _ => ⟨1, 0⟩

/-- Exact rational quartic factor structure `(λ^2 - 2α λ + r)(λ^2 - 2β λ + s)` (scaled by common
positive denominator `q > 0`, so `α = a / q, β = b / q, r = rn / q, s = sn / q`) matching
`P_6(λ) = λ^4 - 3λ^3 + 2λ^2 + 0·λ + 1`! -/
def IsC6QuarticFactorization (a b rn sn q : Int) : Prop :=
  0 < q ∧ 0 < rn ∧ 0 < sn ∧
  2 * (a + b) = 3 * q ∧
  a * sn + b * rn = 0

/-! ## Section 4: Finite-Field `2 x 2` Symmetric Trace-Rank Dichotomy (`ERR-05` / `mo-298064`) -/

/-- Exact determinant mod `p` of a `2 x 2` symmetric matrix `[[x, y], [y, z]]`. -/
def sym2DetMod (p x y z : Nat) : Nat :=
  (x * z + p * p - (y * y) % p) % p

/-- Exact rank of a `2 x 2` symmetric matrix `[[x, y], [y, z]]` over `ℤ/pℤ` (`p` prime):
0 if all entries vanish mod `p`, 1 if nonzero with vanishing determinant mod `p`, else 2. -/
def sym2Rank (p x y z : Nat) : Nat :=
  if x % p == 0 && y % p == 0 && z % p == 0 then 0
  else if (x * z) % p == (y * y) % p then 1
  else 2

/-- Exact count `|S_a(2, t, F_p)|` of symmetric `2 x 2` matrices over `ℤ/pℤ` (`x, y, z ∈ {0..p-1}`)
with rank `t` and trace `(x + z) % p = a % p`. -/
def sym2Count (p t a : Nat) : Nat :=
  ((List.range p).foldl (fun acc1 x =>
    (List.range p).foldl (fun acc2 y =>
      let z := (p + a % p - x % p) % p
      if sym2Rank p x y z == t then acc2 + 1 else acc2) acc1) 0)

/-- Exact count of solutions `(u, v) ∈ (ℤ/pℤ)^2` to `u^2 + v^2 ≡ c (mod p)`. -/
def circleCount (p c : Nat) : Nat :=
  (List.range p).foldl (fun acc1 u =>
    (List.range p).foldl (fun acc2 v =>
      if (u * u + v * v) % p == c % p then acc2 + 1 else acc2) acc1) 0

/-- Elementary primality predicate (zero-Mathlib, decidable for concrete `p`). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-! ## Section 5: Non-Degenerate Resolvers (`mo-331165`, `mo-217457`, `wp-holyhedron`) & Ledger -/

/-- Exact rational number (unreduced pair `num / den` with `den > 0`) for zero-Mathlib exact checks. -/
structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def ExactRat.eqv (x y : ExactRat) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

def ExactRat.lt (x y : ExactRat) : Prop :=
  x.num * (y.den : Int) < y.num * (x.den : Int)

/-- Exact vector-calculus components for Berger's solenoidal-current equation `mo-331165`:
for `ρ(x,y,z) = 1 + x^2`, `v(x,y,z) = (0, 1/(1+x^2), 0)`, the flux `J = ρ (B × v)` equals
`(B_z, 0, -B_x)`, which is CONSTANT in `(x, y, z)`, so `div(ρ B × v) = 0` identically for EVERY `B`!
Meanwhile `grad ρ(x,y,z) = (2x, 0, 0)` is strictly nonzero for every `x ≠ 0`, and `v · grad ρ = 0`! -/
def bergerFlux (bx _by_ bz : Int) (_x _y _z : Int) : Int × Int × Int :=
  -- Since ρ(x) * v(x) = (0, 1, 0), B × (ρ v) = (by*0 - bz*1, bz*0 - bx*0, bx*1 - by*0) = (-bz, 0, bx)!
  (-bz, 0, bx)

def bergerGradRho (x _y _z : Int) : Int × Int × Int :=
  (2 * x, 0, 0)

def bergerRhoTimesV : Int × Int × Int :=
  (0, 1, 0)

/-- Exact integer recurrence for `mo-217457` on the strictly non-degenerate symmetric-support
distribution `P(0,0,0) = 1/4`, `P(1,1,1) = 3/4` (all 3 claim marginals are `Bernoulli(3/4)`!).
Here `s_0 = 1/4, s_3 = 3/4, s_k = 0` otherwise; `a_0 = b_0 = c_0 = 1/4`, `a_1 = b_1 = c_1 = 3/4`!
All values `α_n, β_n` are EXACT INTEGERS!
  `α_0 = 1, α_1 = 0, α_2 = -1/(b_0 c_0) = -16`
  `α_{n+3} = 4 * (α_n + force_α(n+3) - (3/4) * α_n)` -> wait: `k=2` gives `s_3 * α_n = (3/4) α_n`!
  So `(α_n - (3/4) α_n + force_α(n+3)) / (1/4) = α_n + 4 * force_α(n+3)`!
  For `n = 0` (`n+3 = 3`): `force_α(3) = -a_1 = -3/4`, so `α_3 = α_0 + 4*(-3/4) = 1 - 3 = -2`!
  For `n ≥ 1` (`n+3 ≥ 4`): `force_α(n+3) = -a_{n+1} = 0`, so `α_{n+3} = α_n`!
  Thus `α` is EXACTLY PERIOD-3: `[1, 0, -16, -2, 0, -16, ...]` for `n ≥ 1`!
  And `β_0 = 0, β_1 = 1, β_2 = -c_1/c_0 - 1/b_0 = -3 - 4 = -7`,
  `force_β(3) = -a_1 c_0 + c_0 (a_0 b_2 + a_1 b_1 + a_2 b_0) = -(3/16) + (1/4)(9/16) = -3/64`!
  Wait: `s_3` term in `seq`: `∑_{k < n+2} s_{k+1} u_{n+2-k}`:
  At `n = 0`: `k ∈ {0, 1}`, so `s_1 u_2 + s_2 u_1 = 0` (since `s_1 = s_2 = 0`!)!
  At `n ≥ 1`: `k = 2 < n + 2`, so `s_3 u_n = (3/4) u_n`!
  Let's encode the EXACT literal `seq` recurrence with denominator scaling so ZERO hand simplification is trusted! -/
def mo217457S (k : Nat) : Int :=
  if k == 0 then 1 else if k == 3 then 3 else 0 -- scaled by 4 (i.e. s_k = mo217457S k / 4)

def mo217457Marg (k : Nat) : Int :=
  if k == 0 then 1 else if k == 1 then 3 else 0 -- scaled by 4 (a_k = b_k = c_k = mo217457Marg k / 4)

/-- Pure structurally-recursive history builder for `α_n` (stored as `[α_0, α_1, ..., α_{m-1}]`),
enabling instant kernel reduction without well-founded recursion overhead. -/
def mo217457AlphaHist : Nat → List Int
  | 0 => []
  | 1 => [1]
  | 2 => [1, 0]
  | 3 => [1, 0, -16]
  | k + 4 =>
      let prev := mo217457AlphaHist (k + 3)
      let n := k
      let sumTerm := (List.range (n + 2)).foldl
        (fun acc j => acc + mo217457S (j + 1) * prev.getD (n + 2 - j) 0) 0
      let next := 4 * prev.getD n 0 - mo217457Marg (n + 1) - sumTerm
      prev ++ [next]

def mo217457Alpha (n : Nat) : Int :=
  (mo217457AlphaHist (n + 1)).getD n 0

/-- Pure structurally-recursive history builder for `64 * β_n`. -/
def mo217457Beta64Hist : Nat → List Int
  | 0 => []
  | 1 => [0]
  | 2 => [0, 64]
  | 3 => [0, 64, -448]
  | k + 4 =>
      let prev := mo217457Beta64Hist (k + 3)
      let n := k
      let m := n + 3
      let conv := (List.range m).foldl
        (fun acc j => acc + mo217457Marg j * mo217457Marg (m - 1 - j)) 0
      let force64 := -4 * mo217457Marg (m - 2) + conv
      let sumTerm := (List.range (n + 2)).foldl
        (fun acc j => acc + mo217457S (j + 1) * prev.getD (n + 2 - j) 0) 0
      let next := 4 * prev.getD n 0 + 4 * force64 - sumTerm
      prev ++ [next]

def mo217457Beta64 (n : Nat) : Int :=
  (mo217457Beta64Hist (n + 1)).getD n 0

/-- Exact `64 * D_h(n)` determinant for `mo-217457` on `P(0,0,0)=1/4, P(1,1,1)=3/4`. -/
def mo217457Det64 (h n : Nat) : Int :=
  mo217457Alpha n * mo217457Beta64 (n + h) - mo217457Beta64 n * mo217457Alpha (n + h)

/-! ## Section 6: Pinned `2026-12-06` LTS Ledger Snapshot Constants -/

def ltsSolvedOpen : Nat := 3093
def ltsSolvedPending : Nat := 12839
def ltsSolvedKnown : Nat := 8130
def ltsSolvedMisstated : Nat := 1926
def ltsSolvedStep : Nat := 16864
def ltsSolvedWarmup : Nat := 82

def ltsPtsOpen : Nat := 139966
def ltsPtsPending : Nat := 588048
def ltsPtsKnown : Nat := 294891
def ltsPtsMisstated : Nat := 93859
def ltsPtsStep : Nat := 85636
def ltsPtsWarmup : Nat := 193

def ltsTotalSolved : Nat :=
  ltsSolvedOpen + ltsSolvedPending + ltsSolvedKnown + ltsSolvedMisstated + ltsSolvedStep + ltsSolvedWarmup

def ltsTotalPoints : Nat :=
  ltsPtsOpen + ltsPtsPending + ltsPtsKnown + ltsPtsMisstated + ltsPtsStep + ltsPtsWarmup

def ltsPlaceholdersTotal : Nat := 229
def ltsPlaceholdersGuarded : Nat := 3
def ltsWpPendingTotal : Nat := 6
def ltsWpPendingDefective : Nat := 5
def ltsWpPendingDefectivePts : Nat := 162 + 144 + 96 + 96 + 96

/-! ## Section 7: Exact Block-Similarity Transpose Isospectrality, `C_{4r}` Resonant Perturbation & `3×3` Trace-Rank -/

/-- Digraph transpose `A^T` (edge reversal `i → j` becomes `j → i`). -/
def adjTranspose {n : Nat} (A : AdjMat n) : AdjMat n :=
  fun i j => A j i

/-- Integer matrix transpose `M^T`. -/
def matTranspose {m : Nat} (M : IntMat m) : IntMat m :=
  fun r c => M c r

/-- Exact integer matrix multiplication `(M1 * M2)_{r,c} = ∑_k M1_{r,k} M2_{k,c}`. -/
def matMul {m : Nat} (M1 M2 : IntMat m) : IntMat m :=
  fun r c => (List.finRange m).foldl (fun acc k => acc + M1 r k * M2 k c) 0

/-- Identity integer matrix `I_m`. -/
def idMat (m : Nat) : IntMat m :=
  fun r c => if r = c then 1 else 0

/-- Upper-triangular block similarity matrix `S = [[I, I], [0, I]]`. -/
def blockS (n : Nat) : IntMat (2 * n) :=
  fun r c =>
    if r.val = c.val then 1
    else if r.val < n ∧ c.val = r.val + n then 1
    else 0

/-- Inverse block similarity matrix `S⁻¹ = [[I, -I], [0, I]]`. -/
def blockSInv (n : Nat) : IntMat (2 * n) :=
  fun r c =>
    if r.val = c.val then 1
    else if r.val < n ∧ c.val = r.val + n then -1
    else 0

/-- Diagonal signature involution `Σ = [[I, 0], [0, -I]]`. -/
def blockSigma (n : Nat) : IntMat (2 * n) :=
  fun r c =>
    if r.val = c.val then (if r.val < n then 1 else -1)
    else 0

/-- Conjugated block matrix `T(A) = S M(A) S⁻¹ = [[0, D - A], [A - B, B + D - A]]`. -/
def blockT {n : Nat} (A : AdjMat n) : IntMat (2 * n) :=
  fun r c =>
    if hr : r.val < n then
      let i : Fin n := ⟨r.val, hr⟩
      if hc : c.val < n then
        0
      else
        let j : Fin n := ⟨c.val - n, by omega⟩
        (if i = j then colSum A i else 0) - (if A i j then 1 else 0)
    else
      let i : Fin n := ⟨r.val - n, by omega⟩
      if hc : c.val < n then
        let j : Fin n := ⟨c.val, hc⟩
        (if A i j then 1 else 0) - (if i = j then rowSum A i else 0)
      else
        let j : Fin n := ⟨c.val - n, by omega⟩
        (if i = j then rowSum A i + colSum A i else 0) - (if A i j then 1 else 0)

/-- Exact Gaussian-integer arithmetic helpers for Rayleigh-Schrödinger perturbation on `C_{4r}`. -/
def GaussInt.add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def GaussInt.sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def GaussInt.mul (x y : GaussInt) : GaussInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- `(-i)^d` in `ℤ[i]` (exact 4-periodic Gaussian power). -/
def negIPow (d : Nat) : GaussInt :=
  match d % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

/-- Exact first-order perturbation numerator `w^T (ΔM_{0→d}) u = (2 + 2i) - (1 + 3i)(-i)^d` on `C_{4r}`. -/
def c4rPerturbNum (d : Nat) : GaussInt :=
  GaussInt.sub ⟨2, 2⟩ (GaussInt.mul ⟨1, 3⟩ (negIPow d))

/-- Exact real and imaginary numerators of `40 r · δλ = (w^T ΔM u) · (3 - i)` (denominator `40 r > 0`). -/
def c4rShiftScaled40 (d : Nat) : GaussInt :=
  GaussInt.mul (c4rPerturbNum d) ⟨3, -1⟩

/-- Exact rank of a `3 x 3` symmetric matrix `[[a, d, e], [d, b, f], [e, f, c]]` over `ℤ/pℤ` (`p` prime). -/
def sym3Rank (p a b c d e f : Nat) : Nat :=
  let detMod := (a * ((b * c + p * p - (f * f) % p) % p)
               + p * p * p - (d * ((d * c + p * p - (f * e) % p) % p)) % p
               + e * ((d * f + p * p - (b * e) % p) % p)) % p
  if detMod != 0 then 3
  else
    let m1 := (a * b + p * p - (d * d) % p) % p
    let m2 := (a * c + p * p - (e * e) % p) % p
    let m3 := (b * c + p * p - (f * f) % p) % p
    let m4 := (a * f + p * p - (d * e) % p) % p
    let m5 := (d * f + p * p - (b * e) % p) % p
    let m6 := (d * c + p * p - (e * f) % p) % p
    if m1 != 0 || m2 != 0 || m3 != 0 || m4 != 0 || m5 != 0 || m6 != 0 then 2
    else if a % p != 0 || b % p != 0 || c % p != 0 || d % p != 0 || e % p != 0 || f % p != 0 then 1
    else 0

/-- Shallow-recursion exact count `|S_tr(3, t, F_p)|` of `3 x 3` symmetric matrices over `ℤ/pℤ`
with rank `t` and trace `tr` (splits `p^5 = p^2 × p^3` so recursion depth is `≤ p^3 = 27` for `p = 3`). -/
def sym3CountInner (p t tr a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let f := k % p
      let q1 := k / p
      let e := q1 % p
      let d := q1 / p
      let c := (2 * p + tr % p - a % p - b % p) % p
      sym3CountInner p t tr a b k (if sym3Rank p a b c d e f == t then acc + 1 else acc)

def sym3CountOuter (p t tr : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let b := k % p
      let a := k / p
      sym3CountOuter p t tr k (sym3CountInner p t tr a b (p * p * p) acc)

def sym3Count (p t tr : Nat) : Nat :=
  sym3CountOuter p t tr (p * p) 0

end

end FormalErrataSentinel
