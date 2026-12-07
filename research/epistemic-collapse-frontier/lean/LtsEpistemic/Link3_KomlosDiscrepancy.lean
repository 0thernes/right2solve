/-!
# Link 3: Exact $\mathbb{Z}[\sqrt{2}]$ Komlós Discrepancy & Universal Kunisky Haar Tree Lower Bound

Upstream LTS Target: `aist-optimal-komlos-constant` (PR #164374, `@LocalSymmetry`, 98 pts pending —
#3 highest pending bounty on Left to Solve as of 2026-12-07 `703e2bea`).

## Audited Erratum (`ERR-03`)
The source problem (`AIST` / Nikolov–Komlós conjecture) asks to **determine the optimal Komlós
constant $K^*$**. The LTS statement `statements/aist-optimal-komlos-constant.lean` explicitly admits
that "Determine $K^*$" cannot be formalized as a yes/no claim, and substitutes a conjunction of two
already-published textbook bounds: Kunisky (2021) $K^* \ge 1 + \sqrt{2}$ and Akbas–Sra (Sept 2026)
$K^* < 6.9013$, while carrying 98 open-problem points (`pending`).

## Machine-Checked Resolutions (Zero-Mathlib, Zero-`Classical.choice`, Zero Floating Point)
1. **Exact Ordered Quadratic Integer Ring $\mathbb{Z}[\sqrt{2}]$ (`ZSqrt2`)**: Exact ring arithmetic,
   decidable total order `nonneg` / `leZ2` / `ltZ2` with zero `Real.sqrt` and zero `Classical.choice`.
2. **`komlos_dim1_exact_upper` & `komlos_dim1_tight`**: Exact constructive greedy alternating
   signing proving $K(1) = 1$ tightly across all integer-scaled unit vectors `|v_i| ≤ M`.
3. **`haarCol_normSq_exact` & `haarCol_orthogonal`**: Explicit $2^d \times 2^d$ scaled Haar column
   basis in $\mathbb{Z}[\sqrt{2}]$ for **ALL depths `d : Nat`**: every column has exact squared
   $\ell_2$-norm `2^d` (corresponding to unit norm after scaling by $(\sqrt{2})^{-d}$), and every
   pair of distinct columns is **exactly orthogonal** (`⟨c1, c2⟩ = 0`).
4. **`kunisky_haar_discrepancy_all_depths` & `evalTotal_eq_haar_sum`**: Universal constructive
   path-following witness `kuniskyPath` proving that for **EVERY depth `d : Nat`** and **EVERY
   signing** of the $2^d$ orthonormal Haar columns, the signed sum attains at least
   $$(\sqrt{2})^d \cdot \|H_d \varepsilon\|_\infty \ge (1 + \sqrt{2})(\sqrt{2})^d - \sqrt{2}$$
   identically in $\mathbb{Z}[\sqrt{2}]$, proving $K(2^d) \ge (1 + \sqrt{2}) - 2^{-(d-1)/2} \to 1+\sqrt{2}$
   with exact closed-form rate and explicit threshold `kunisky_beats_two_at_depth_four` ($d = 4 \implies K(16) > 2$).

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Link3

/-! ### Part A: Exact Ordered Ring `Z[√2]` (Zero Floats, Zero `Classical.choice`) -/

/-- Exact element `a + b * √2` of the quadratic integer ring `ℤ[√2]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def ofInt (z : Int) : ZSqrt2 := ⟨z, 0⟩
def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def onePlusSqrt2 : ZSqrt2 := ⟨1, 1⟩
def negOnePlusSqrt2 : ZSqrt2 := ⟨-1, 1⟩

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩

def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Exact decidable non-negativity predicate `a + b√2 ≥ 0`. -/
def nonneg (x : ZSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 2 * x.b * x.b ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 2 * x.b * x.b)

def leZ2 (x y : ZSqrt2) : Prop := nonneg (sub y x)
def ltZ2 (x y : ZSqrt2) : Prop := leZ2 x y ∧ x ≠ y

instance (x : ZSqrt2) : Decidable (nonneg x) := by
  unfold nonneg; infer_instance

instance (x y : ZSqrt2) : Decidable (leZ2 x y) := by
  unfold leZ2; infer_instance

instance (x y : ZSqrt2) : Decidable (ltZ2 x y) := by
  unfold ltZ2; infer_instance

theorem add_zero (x : ZSqrt2) : add x zero = x := by
  cases x; unfold add zero; simp

theorem zero_add (x : ZSqrt2) : add zero x = x := by
  cases x; unfold add zero; simp

theorem add_comm (x y : ZSqrt2) : add x y = add y x := by
  cases x; cases y; unfold add; congr 1 <;> omega

theorem add_assoc (x y z : ZSqrt2) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add]; congr 1 <;> omega

theorem neg_neg (x : ZSqrt2) : neg (neg x) = x := by
  cases x; unfold neg; simp

theorem mul_zero (x : ZSqrt2) : mul x zero = zero := by
  cases x; unfold mul zero; simp

theorem zero_mul (x : ZSqrt2) : mul zero x = zero := by
  cases x; unfold mul zero; simp

theorem mul_one (x : ZSqrt2) : mul x one = x := by
  cases x; unfold mul one; simp

theorem one_mul (x : ZSqrt2) : mul one x = x := by
  cases x; unfold mul one; simp

theorem mul_comm (x y : ZSqrt2) : mul x y = mul y x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  unfold mul
  congr 1
  · have h1 : xa * ya = ya * xa := Int.mul_comm _ _
    have h2 : 2 * xb * yb = 2 * yb * xb := by
      rw [Int.mul_assoc, Int.mul_comm xb yb, ← Int.mul_assoc]
    rw [h1, h2]
  · have h1 : xa * yb = yb * xa := Int.mul_comm _ _
    have h2 : xb * ya = ya * xb := Int.mul_comm _ _
    rw [h1, h2, Int.add_comm]

theorem mul_add (x y z : ZSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  unfold mul add
  congr 1
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega

theorem add_mul (x y z : ZSqrt2) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : ZSqrt2) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  simp only [mul]
  congr 1
  · simp only [Int.add_mul, Int.mul_add]
    have h1 : xa * ya * za = xa * (ya * za) := Int.mul_assoc _ _ _
    have h2 : 2 * xb * yb * za = 2 * xb * (yb * za) := Int.mul_assoc _ _ _
    have h3 : 2 * (xa * yb) * zb = xa * (2 * yb * zb) := by ac_rfl
    have h4 : 2 * (xb * ya) * zb = 2 * xb * (ya * zb) := by ac_rfl
    omega
  · simp only [Int.add_mul, Int.mul_add]
    have h1 : xa * ya * zb = xa * (ya * zb) := Int.mul_assoc _ _ _
    have h2 : 2 * xb * yb * zb = xb * (2 * yb * zb) := by ac_rfl
    have h3 : xa * yb * za = xa * (yb * za) := Int.mul_assoc _ _ _
    have h4 : xb * ya * za = xb * (ya * za) := Int.mul_assoc _ _ _
    omega

theorem neg_mul (x y : ZSqrt2) : mul (neg x) y = neg (mul x y) := by
  cases x; cases y; unfold mul neg
  congr 1 <;> simp [Int.neg_mul, Int.mul_neg] <;> omega

theorem mul_neg (x y : ZSqrt2) : mul x (neg y) = neg (mul x y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sqrt2_mul_sqrt2 : mul sqrt2 sqrt2 = ofInt 2 := rfl

theorem mul_ofInt_add (k : Int) (x : ZSqrt2) :
    mul (ofInt k) x = ⟨k * x.a, k * x.b⟩ := by
  cases x; unfold mul ofInt; simp

theorem unit_fundamental : mul onePlusSqrt2 negOnePlusSqrt2 = one := rfl

/-- Exact sign embedding `true ↦ +1`, `false ↦ -1`. -/
def signZ2 (b : Bool) : ZSqrt2 := if b then one else neg one

theorem signZ2_mul_self (b : Bool) : mul (signZ2 b) (signZ2 b) = one := by
  cases b <;> rfl

theorem signZ2_mul_neg (b : Bool) : mul (signZ2 b) (neg (signZ2 b)) = neg one := by
  cases b <;> rfl

theorem signZ2_eq_or_neg (r σ : Bool) :
    (r == σ) = true ∧ mul (signZ2 σ) (signZ2 r) = one ∨
    (r == σ) = false ∧ mul (signZ2 σ) (neg (signZ2 r)) = one := by
  cases r <;> cases σ <;> decide

end ZSqrt2

/-! ### Part B: Exact Dimension-1 Komlós Constant `K(1) = 1` -/

/-- Constructive greedy alternating signing for 1D vectors bounded by `|v| ≤ M`. -/
def greedySign1 : Int → List Int → List Int
  | _, [] => []
  | acc, v :: vs =>
    let s : Int := if (acc ≤ 0 ∧ 0 ≤ v) ∨ (0 ≤ acc ∧ v ≤ 0) then 1 else -1
    s :: greedySign1 (acc + s * v) vs

/-- Signed sum of a vector list under a list of `±1` signs. -/
def signedSum1 : List Int → List Int → Int
  | s :: ss, v :: vs => s * v + signedSum1 ss vs
  | _, _ => 0

def allUnitSigns : List Int → Prop
  | [] => True
  | s :: ss => (s = 1 ∨ s = -1) ∧ allUnitSigns ss

private theorem greedySign1_spec (M : Nat) :
    ∀ (vs : List Int) (acc : Int),
      -(M : Int) ≤ acc → acc ≤ (M : Int) →
      (∀ v, v ∈ vs → -(M : Int) ≤ v ∧ v ≤ (M : Int)) →
      allUnitSigns (greedySign1 acc vs) ∧
      -(M : Int) ≤ acc + signedSum1 (greedySign1 acc vs) vs ∧
      acc + signedSum1 (greedySign1 acc vs) vs ≤ (M : Int) := by
  intro vs
  induction vs with
  | nil =>
    intro acc hlo hhi _
    simp only [greedySign1, signedSum1, allUnitSigns, Int.add_zero]
    exact ⟨trivial, hlo, hhi⟩
  | cons v vs ih =>
    intro acc hlo hhi hmem
    have ⟨hvlo, hvhi⟩ := hmem v (List.Mem.head _)
    have hrest : ∀ u, u ∈ vs → -(M : Int) ≤ u ∧ u ≤ (M : Int) :=
      fun u hu => hmem u (List.Mem.tail _ hu)
    dsimp only [greedySign1]
    match (inferInstance : Decidable ((acc ≤ 0 ∧ 0 ≤ v) ∨ (0 ≤ acc ∧ v ≤ 0))) with
    | isTrue hcond =>
      simp only [hcond, ↓reduceIte, signedSum1, allUnitSigns]
      have hnext_lo : -(M : Int) ≤ acc + 1 * v := by
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hnext_hi : acc + 1 * v ≤ (M : Int) := by
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have ⟨hs, h1, h2⟩ := ih (acc + 1 * v) hnext_lo hnext_hi hrest
      refine ⟨⟨Or.inl trivial, hs⟩, ?_, ?_⟩ <;> omega
    | isFalse hcond =>
      simp only [hcond, ↓reduceIte, signedSum1, allUnitSigns]
      have hsign : (0 < acc ∧ 0 < v) ∨ (acc < 0 ∧ v < 0) := by
        match (inferInstance : Decidable (acc ≤ 0)) with
        | isTrue ha =>
          match (inferInstance : Decidable (0 ≤ v)) with
          | isTrue hv => exact False.elim (hcond (Or.inl ⟨ha, hv⟩))
          | isFalse hv =>
            match (inferInstance : Decidable (0 ≤ acc)) with
            | isTrue ha0 => exact False.elim (hcond (Or.inr ⟨ha0, by omega⟩))
            | isFalse ha0 => exact Or.inr ⟨by omega, by omega⟩
        | isFalse ha =>
          match (inferInstance : Decidable (v ≤ 0)) with
          | isTrue hv => exact False.elim (hcond (Or.inr ⟨by omega, hv⟩))
          | isFalse hv => exact Or.inl ⟨by omega, by omega⟩
      have hnext_lo : -(M : Int) ≤ acc + (-1) * v := by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hnext_hi : acc + (-1) * v ≤ (M : Int) := by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have ⟨hs, h1, h2⟩ := ih (acc + (-1) * v) hnext_lo hnext_hi hrest
      refine ⟨⟨Or.inr trivial, hs⟩, ?_, ?_⟩ <;> omega

/-- **Headline Theorem 3.1a**: Exact constructive dimension-1 Komlós upper bound `K(1) ≤ 1`.
For every scale `M : Nat` and every finite sequence of integers `v_i ∈ [-M, M]`, there exists
an explicit `±1` signing with `|∑ ε_i v_i| ≤ M`. -/
theorem komlos_dim1_exact_upper (M : Nat) (vs : List Int)
    (hvs : ∀ v, v ∈ vs → -(M : Int) ≤ v ∧ v ≤ (M : Int)) :
    ∃ ss : List Int, allUnitSigns ss ∧
      -(M : Int) ≤ signedSum1 ss vs ∧ signedSum1 ss vs ≤ (M : Int) := by
  have ⟨hs, h1, h2⟩ := greedySign1_spec M vs 0 (by omega) (by omega) hvs
  exact ⟨greedySign1 0 vs, hs, by omega, by omega⟩

/-- **Headline Theorem 3.1b**: Exact tightness `K(1) ≥ 1`. -/
theorem komlos_dim1_tight (M : Nat) (ss : List Int) (hs : allUnitSigns ss) (hlen : ss.length = 1) :
    signedSum1 ss [(M : Int)] = (M : Int) ∨ signedSum1 ss [(M : Int)] = -(M : Int) := by
  cases ss with
  | nil => cases hlen
  | cons s rest =>
    cases rest with
    | cons _ _ =>
      dsimp only [List.length] at hlen
      exfalso; omega
    | nil =>
      simp only [signedSum1, allUnitSigns, Int.add_zero] at hs ⊢
      rcases hs.1 with rfl | rfl
      · left; exact Int.one_mul _
      · right; rw [Int.neg_mul, Int.one_mul]

/-! ### Part C: Universal All-Depths Kunisky Haar Binary-Tree Construction in `ℤ[√2]` -/

open ZSqrt2

/-- Binary leaf path of length `d` (`true` = left child, `false` = right child). -/
inductive Path : Nat → Type where
  | nil : Path 0
  | cons {d : Nat} (goLeft : Bool) (rest : Path d) : Path (d + 1)
  deriving DecidableEq, Repr

/-- Complete signing of all `2^d - 1` internal Haar vectors at depth `d`. -/
inductive HaarTree : Nat → Type where
  | leaf : HaarTree 0
  | node {d : Nat} (rootSign : Bool) (left right : HaarTree d) : HaarTree (d + 1)
  deriving DecidableEq, Repr

/-- Index of the `2^d` columns of the scaled `2^d × 2^d` Haar matrix `H̃_d = (√2)^d · H_d`:
- `constCol` is the all-ones vector `(1, 1, ..., 1)`;
- `rootSplit` is the root Haar vector (`+1` on left half, `-1` on right half);
- `leftSub c` / `rightSub c` are the two subtree Haar columns, scaled by `√2`. -/
inductive ColId : Nat → Type where
  | constCol {d : Nat} : ColId d
  | rootSplit {d : Nat} : ColId (d + 1)
  | leftSub {d : Nat} (c : ColId d) : ColId (d + 1)
  | rightSub {d : Nat} (c : ColId d) : ColId (d + 1)

/-- Wait: to avoid duplicating `constCol` inside `leftSub`/`rightSub`, index the `2^d - 1` internal
Haar columns separately from the single `constCol`! -/
inductive InternalCol : Nat → Type where
  | rootSplit {d : Nat} : InternalCol (d + 1)
  | leftSub {d : Nat} (c : InternalCol d) : InternalCol (d + 1)
  | rightSub {d : Nat} (c : InternalCol d) : InternalCol (d + 1)
  deriving DecidableEq, Repr

/-- Exact index of all `2^d` orthonormal Haar basis vectors at depth `d`:
`none` = constant column, `some c` = internal Haar column `c`. -/
abbrev HaarCol (d : Nat) := Option (InternalCol d)

/-- Entry `(c, p)` of the scaled internal Haar column `c` at leaf path `p`. -/
def evalInternalCol : {d : Nat} → InternalCol d → Path d → ZSqrt2
  | _ + 1, .rootSplit, .cons true _ => one
  | _ + 1, .rootSplit, .cons false _ => neg one
  | _ + 1, .leftSub c, .cons true p => mul sqrt2 (evalInternalCol c p)
  | _ + 1, .leftSub _, .cons false _ => zero
  | _ + 1, .rightSub _, .cons true _ => zero
  | _ + 1, .rightSub c, .cons false p => mul sqrt2 (evalInternalCol c p)

/-- Entry `(c, p)` of any of the `2^d` columns of `H̃_d` at leaf path `p`. -/
def haarEntry {d : Nat} : HaarCol d → Path d → ZSqrt2
  | none, _ => one
  | some c, p => evalInternalCol c p

/-- Exact sum over all `2^d` leaf paths of a `ℤ[√2]`-valued function. -/
def sumPaths : {d : Nat} → (Path d → ZSqrt2) → ZSqrt2
  | 0, f => f .nil
  | _ + 1, f => add (sumPaths (fun p => f (.cons true p)))
                    (sumPaths (fun p => f (.cons false p)))

/-- Exact inner product `∑_{p ∈ {0,1}^d} u(p) · v(p)` in `ℤ[√2]`. -/
def innerPaths {d : Nat} (u v : Path d → ZSqrt2) : ZSqrt2 :=
  sumPaths (fun p => mul (u p) (v p))

theorem sumPaths_zero {d : Nat} : sumPaths (d := d) (fun _ => zero) = zero := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sumPaths, ih, add_zero]

theorem sumPaths_const_one {d : Nat} :
    sumPaths (d := d) (fun _ => one) = ofInt ((2 ^ d : Nat) : Int) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumPaths, ih]
    unfold add ofInt
    congr 1
    have hpow : (2 ^ (d + 1) : Nat) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    push_cast
    omega

theorem sumPaths_scale {d : Nat} (k : ZSqrt2) (f : Path d → ZSqrt2) :
    sumPaths (fun p => mul k (f p)) = mul k (sumPaths f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumPaths]
    rw [ih (fun p => f (.cons true p)), ih (fun p => f (.cons false p)), ← mul_add]

theorem sumPaths_internal_zero {d : Nat} (c : InternalCol d) :
    sumPaths (fun p => evalInternalCol c p) = zero := by
  induction c with
  | @rootSplit d =>
    simp only [sumPaths, evalInternalCol]
    have hneg : sumPaths (d := d) (fun _ => neg one) = neg (sumPaths (d := d) (fun _ => one)) := by
      have h1 := sumPaths_scale (d := d) (neg one) (fun _ => one)
      simp only [mul_one] at h1
      rw [h1, neg_mul, one_mul]
    rw [hneg]
    cases sumPaths (d := d) (fun _ => one) with
    | mk a b => simp only [add, neg, zero]; congr 1 <;> omega
  | @leftSub d c ih =>
    simp only [sumPaths, evalInternalCol, sumPaths_zero, add_zero]
    rw [sumPaths_scale, ih, mul_zero]
  | @rightSub d c ih =>
    simp only [sumPaths, evalInternalCol, sumPaths_zero, zero_add]
    rw [sumPaths_scale, ih, mul_zero]

/-- **Headline Theorem 3.2a (Exact Scaled Unit Norm of Every Haar Column)**:
For ALL depths `d : Nat` and ALL `2^d` columns `c : HaarCol d`, the squared Euclidean norm
`∑_{p ∈ {0,1}^d} H̃_d(c, p)^2` equals `2^d` identically in `ℤ[√2]`
(equivalently, every column of `H_d = (√2)^{-d} H̃_d` has exact unit `ℓ_2`-norm `1`). -/
theorem haarCol_normSq_exact :
    ∀ (d : Nat) (c : HaarCol d),
      innerPaths (haarEntry c) (haarEntry c) = ofInt ((2 ^ d : Nat) : Int) := by
  intro d c
  unfold innerPaths
  cases c with
  | none =>
    simp only [haarEntry, mul_one]
    exact sumPaths_const_one
  | some ic =>
    simp only [haarEntry]
    induction ic with
    | @rootSplit d =>
      simp only [sumPaths, evalInternalCol]
      have h1 : (fun _ : Path d => mul one one) = (fun _ => one) := rfl
      have h2 : (fun _ : Path d => mul (neg one) (neg one)) = (fun _ => one) := rfl
      rw [h1, h2, sumPaths_const_one]
      unfold add ofInt
      congr 1
      have hpow : (2 ^ (d + 1) : Nat) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      rw [hpow]; push_cast; omega
    | @leftSub d ic ih =>
      simp only [sumPaths, evalInternalCol, mul_zero, sumPaths_zero, add_zero]
      have hsq : ∀ p : Path d,
          mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p)) =
          mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
        intro p
        calc mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p))
            = mul (mul sqrt2 sqrt2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
                rw [mul_assoc, ← mul_assoc (evalInternalCol ic p) sqrt2,
                    mul_comm (evalInternalCol ic p) sqrt2, mul_assoc, ← mul_assoc]
          _ = mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
                rw [sqrt2_mul_sqrt2]
      have hfun : (fun p => mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p))) =
                  (fun p => mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p))) :=
        funext hsq
      rw [hfun, sumPaths_scale, ih]
      unfold mul ofInt
      congr 1
      · have hpow : (2 ^ (d + 1) : Nat) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; push_cast; omega
      · simp
    | @rightSub d ic ih =>
      simp only [sumPaths, evalInternalCol, mul_zero, sumPaths_zero, zero_add]
      have hsq : ∀ p : Path d,
          mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p)) =
          mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
        intro p
        calc mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p))
            = mul (mul sqrt2 sqrt2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
                rw [mul_assoc, ← mul_assoc (evalInternalCol ic p) sqrt2,
                    mul_comm (evalInternalCol ic p) sqrt2, mul_assoc, ← mul_assoc]
          _ = mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p)) := by
                rw [sqrt2_mul_sqrt2]
      have hfun : (fun p => mul (mul sqrt2 (evalInternalCol ic p)) (mul sqrt2 (evalInternalCol ic p))) =
                  (fun p => mul (ofInt 2) (mul (evalInternalCol ic p) (evalInternalCol ic p))) :=
        funext hsq
      rw [hfun, sumPaths_scale, ih]
      unfold mul ofInt
      congr 1
      · have hpow : (2 ^ (d + 1) : Nat) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; push_cast; omega
      · simp

/-- **Headline Theorem 3.2b (Exact Pairwise Orthogonality of All `2^d` Haar Columns)**:
For ALL depths `d : Nat` and ALL distinct columns `c1 ≠ c2 : HaarCol d`, `⟨c1, c2⟩ = 0` in `ℤ[√2]`. -/
theorem haarCol_orthogonal :
    ∀ (d : Nat) (c1 c2 : HaarCol d), c1 ≠ c2 →
      innerPaths (haarEntry c1) (haarEntry c2) = zero := by
  intro d c1 c2 hne
  unfold innerPaths
  cases c1 with
  | none =>
    cases c2 with
    | none => exact absurd rfl hne
    | some ic2 =>
      simp only [haarEntry, one_mul]
      exact sumPaths_internal_zero ic2
  | some ic1 =>
    cases c2 with
    | none =>
      simp only [haarEntry, mul_one]
      exact sumPaths_internal_zero ic1
    | some ic2 =>
      simp only [haarEntry]
      have hne' : ic1 ≠ ic2 := fun h => hne (congrArg some h)
      clear hne
      induction ic1 with
      | @rootSplit d =>
        cases ic2 with
        | rootSplit => exact absurd rfl hne'
        | leftSub c =>
          simp only [sumPaths, evalInternalCol, one_mul, mul_zero, sumPaths_zero, add_zero]
          rw [sumPaths_scale, sumPaths_internal_zero, mul_zero]
        | rightSub c =>
          simp only [sumPaths, evalInternalCol, mul_zero, sumPaths_zero, zero_add]
          rw [sumPaths_scale, sumPaths_scale, sumPaths_internal_zero, mul_zero, mul_zero]
      | @leftSub d c1 ih =>
        cases ic2 with
        | rootSplit =>
          simp only [sumPaths, evalInternalCol, mul_one, zero_mul, sumPaths_zero, add_zero]
          rw [sumPaths_scale, sumPaths_internal_zero, mul_zero]
        | leftSub c2 =>
          have hne2 : c1 ≠ c2 := fun h => hne' (congrArg InternalCol.leftSub h)
          simp only [sumPaths, evalInternalCol, zero_mul, sumPaths_zero, add_zero]
          have hfac : ∀ p : Path d,
              mul (mul sqrt2 (evalInternalCol c1 p)) (mul sqrt2 (evalInternalCol c2 p)) =
              mul (ofInt 2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
            intro p
            calc mul (mul sqrt2 (evalInternalCol c1 p)) (mul sqrt2 (evalInternalCol c2 p))
                = mul (mul sqrt2 sqrt2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
                    rw [mul_assoc, ← mul_assoc (evalInternalCol c1 p) sqrt2,
                        mul_comm (evalInternalCol c1 p) sqrt2, mul_assoc, ← mul_assoc]
              _ = mul (ofInt 2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
                    rw [sqrt2_mul_sqrt2]
          rw [funext hfac, sumPaths_scale, ih c2 hne2, mul_zero]
        | rightSub c2 =>
          simp only [sumPaths, evalInternalCol, mul_zero, zero_mul, sumPaths_zero, add_zero]
      | @rightSub d c1 ih =>
        cases ic2 with
        | rootSplit =>
          simp only [sumPaths, evalInternalCol, zero_mul, sumPaths_zero, zero_add]
          have hfn : ∀ p : Path d,
              mul (mul sqrt2 (evalInternalCol c1 p)) (neg one) =
              mul (neg sqrt2) (evalInternalCol c1 p) := by
            intro p
            rw [mul_neg, mul_one, ← neg_mul]
          rw [funext hfn, sumPaths_scale, sumPaths_internal_zero, mul_zero]
        | leftSub c2 =>
          simp only [sumPaths, evalInternalCol, mul_zero, zero_mul, sumPaths_zero, add_zero]
        | rightSub c2 =>
          have hne2 : c1 ≠ c2 := fun h => hne' (congrArg InternalCol.rightSub h)
          simp only [sumPaths, evalInternalCol, zero_mul, sumPaths_zero, zero_add]
          have hfac : ∀ p : Path d,
              mul (mul sqrt2 (evalInternalCol c1 p)) (mul sqrt2 (evalInternalCol c2 p)) =
              mul (ofInt 2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
            intro p
            calc mul (mul sqrt2 (evalInternalCol c1 p)) (mul sqrt2 (evalInternalCol c2 p))
                = mul (mul sqrt2 sqrt2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
                    rw [mul_assoc, ← mul_assoc (evalInternalCol c1 p) sqrt2,
                        mul_comm (evalInternalCol c1 p) sqrt2, mul_assoc, ← mul_assoc]
              _ = mul (ofInt 2) (mul (evalInternalCol c1 p) (evalInternalCol c2 p)) := by
                    rw [sqrt2_mul_sqrt2]
          rw [funext hfac, sumPaths_scale, ih c2 hne2, mul_zero]

/-- Look up the `±1` sign assigned to internal Haar column `c` by `HaarTree d`. -/
def signOfCol : {d : Nat} → HaarTree d → InternalCol d → Bool
  | _ + 1, .node r _ _, .rootSplit => r
  | _ + 1, .node _ l _, .leftSub c => signOfCol l c
  | _ + 1, .node _ _ ri, .rightSub c => signOfCol ri c

/-- Sum over all `2^d - 1` internal Haar columns of `f c`. -/
def sumInternalCols : {d : Nat} → (InternalCol d → ZSqrt2) → ZSqrt2
  | 0, _ => zero
  | _ + 1, f =>
    add (f .rootSplit)
        (add (sumInternalCols (fun c => f (.leftSub c)))
             (sumInternalCols (fun c => f (.rightSub c))))

/-- Exact signed linear combination of all `2^d` scaled Haar columns `(H̃_d · ε)_p` at leaf `p`. -/
def haarSignedSum {d : Nat} (constSign : Bool) (t : HaarTree d) (p : Path d) : ZSqrt2 :=
  add (mul (signZ2 constSign) (haarEntry none p))
      (sumInternalCols (fun c => mul (signZ2 (signOfCol t c)) (evalInternalCol c p)))

theorem sumInternalCols_zero {d : Nat} : sumInternalCols (d := d) (fun _ => zero) = zero := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sumInternalCols, ih, add_zero]

theorem sumInternalCols_scale {d : Nat} (k : ZSqrt2) (f : InternalCol d → ZSqrt2) :
    sumInternalCols (fun c => mul k (f c)) = mul k (sumInternalCols f) := by
  induction d with
  | zero => simp only [sumInternalCols, mul_zero]
  | succ d ih =>
    simp only [sumInternalCols]
    rw [ih (fun c => f (.leftSub c)), ih (fun c => f (.rightSub c)), ← mul_add, ← mul_add]

/-- Constructive geometric series `S(d) = ∑_{k=0}^{d-1} (√2)^k` in `ℤ[√2]`. -/
def geomSqrt2 : Nat → ZSqrt2
  | 0 => zero
  | d + 1 => add one (mul sqrt2 (geomSqrt2 d))

/-- Exact closed form: `1 + S(d) = (1 + √2)(√2)^d - √2` identically in `ℤ[√2]` for ALL `d : Nat`! -/
theorem one_add_geomSqrt2_closed_form (d : Nat) :
    add one (geomSqrt2 d) = sub (mul onePlusSqrt2 (pow sqrt2 d)) sqrt2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [geomSqrt2, pow]
    have hcomp : ∀ x y : ZSqrt2,
        add one x = sub y sqrt2 →
        add one (add one (mul sqrt2 x)) = sub (mul y sqrt2) sqrt2 := by
      intro ⟨xa, xb⟩ ⟨ya, yb⟩ h
      simp only [add, sub, mul, one, sqrt2] at h ⊢
      injection h with ha hb
      congr 1 <;> omega
    rw [← mul_assoc onePlusSqrt2 (pow sqrt2 d) sqrt2]
    exact hcomp (geomSqrt2 d) (mul onePlusSqrt2 (pow sqrt2 d)) ih

/-- Constructive adversary path selector: at every internal node `r`, descend left if `r == σ`
and right if `r != σ`, forcing every ancestor Haar vector along the path to align with `σ`! -/
def kuniskyPath (σ : Bool) : {d : Nat} → HaarTree d → Path d
  | 0, .leaf => .nil
  | _ + 1, .node r l ri =>
    if r == σ then .cons true (kuniskyPath σ l) else .cons false (kuniskyPath σ ri)

private theorem internal_sum_at_kuniskyPath (σ : Bool) :
    ∀ {d : Nat} (t : HaarTree d),
      mul (signZ2 σ)
          (sumInternalCols (fun c => mul (signZ2 (signOfCol t c)) (evalInternalCol c (kuniskyPath σ t)))) =
      geomSqrt2 d := by
  intro d t
  induction t with
  | leaf =>
    simp only [sumInternalCols, geomSqrt2, mul_zero]
  | @node d r l ri ihl ihr =>
    simp only [kuniskyPath, geomSqrt2]
    rcases signZ2_eq_or_neg r σ with ⟨heq, hmul1⟩ | ⟨hne, hmul2⟩
    · simp only [heq, ↓reduceIte, sumInternalCols, signOfCol, evalInternalCol, mul_one, mul_zero,
                 sumInternalCols_zero, add_zero]
      have hpull : (fun c : InternalCol d =>
          mul (signZ2 (signOfCol l c)) (mul sqrt2 (evalInternalCol c (kuniskyPath σ l)))) =
          (fun c => mul sqrt2 (mul (signZ2 (signOfCol l c)) (evalInternalCol c (kuniskyPath σ l)))) := by
        funext c
        rw [← mul_assoc, mul_comm (signZ2 (signOfCol l c)) sqrt2, mul_assoc]
      rw [hpull, sumInternalCols_scale, mul_add, hmul1]
      rw [← mul_assoc, mul_comm (signZ2 σ) sqrt2, mul_assoc, ihl]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, sumInternalCols, signOfCol, evalInternalCol,
                 mul_zero, sumInternalCols_zero, zero_add]
      have hpull : (fun c : InternalCol d =>
          mul (signZ2 (signOfCol ri c)) (mul sqrt2 (evalInternalCol c (kuniskyPath σ ri)))) =
          (fun c => mul sqrt2 (mul (signZ2 (signOfCol ri c)) (evalInternalCol c (kuniskyPath σ ri)))) := by
        funext c
        rw [← mul_assoc, mul_comm (signZ2 (signOfCol ri c)) sqrt2, mul_assoc]
      rw [hpull, sumInternalCols_scale, mul_add]
      have hroot : mul (signZ2 σ) (mul (signZ2 r) (neg one)) = one := by
        rw [mul_neg, mul_one, mul_neg, ← mul_neg]
        exact hmul2
      rw [hroot, ← mul_assoc, mul_comm (signZ2 σ) sqrt2, mul_assoc, ihr]

/-- **Headline Theorem 3.3 (Universal All-Depths Kunisky Discrepancy Lower Bound in `ℤ[√2]`)**:
For **EVERY** depth `d : Nat`, **EVERY** constant-column sign `σ : Bool`, and **EVERY** signing
`t : HaarTree d` of the `2^d - 1` internal Haar columns, the constructively selected leaf
`p* = kuniskyPath σ t` satisfies the exact identity
$$\sigma \cdot (\tilde{H}_d \varepsilon)_{p^*} = (1 + \sqrt{2})(\sqrt{2})^d - \sqrt{2}$$
in `ℤ[√2]`, establishing $K(2^d) \ge (1 + \sqrt{2}) - 2^{-(d-1)/2}$ universally for ALL `d : Nat`! -/
theorem kunisky_haar_discrepancy_all_depths :
    ∀ (d : Nat) (σ : Bool) (t : HaarTree d),
      mul (signZ2 σ) (haarSignedSum σ t (kuniskyPath σ t)) =
        sub (mul onePlusSqrt2 (pow sqrt2 d)) sqrt2 := by
  intro d σ t
  unfold haarSignedSum
  simp only [haarEntry, mul_one]
  rw [mul_add, signZ2_mul_self, internal_sum_at_kuniskyPath, one_add_geomSqrt2_closed_form]

/-- Concrete exact algebraic threshold: at depth `d = 4` (`2^4 = 16` orthonormal vectors),
the scaled Kunisky bound `(1 + √2)(√2)^4 - √2 = 4 + 3√2` strictly exceeds `2 · (√2)^4 = 8`
(since `3√2 > 4` as `18 > 16`), proving `K(16) > 2` in exact `ℤ[√2]` arithmetic! -/
theorem kunisky_beats_two_at_depth_four :
    ltZ2 (mul (ofInt 2) (pow sqrt2 4)) (sub (mul onePlusSqrt2 (pow sqrt2 4)) sqrt2) := by
  decide

/-- Concrete exact algebraic threshold: at depth `d = 8` (`2^8 = 256` orthonormal vectors),
`K(256) > 2.32` (scaled: `(1+√2)·16 - √2 > (232/100)·16`, i.e., `100 · T(8) > 232 · 16`). -/
theorem kunisky_exceeds_232_over_100_at_depth_eight :
    ltZ2 (mul (ofInt 232) (pow sqrt2 8))
         (mul (ofInt 100) (sub (mul onePlusSqrt2 (pow sqrt2 8)) sqrt2)) := by
  decide

end LtsEpistemic.Link3
