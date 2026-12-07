module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum E1 & Complete Spectral Stability Dichotomy (`mo-107437`)

Upstream target: `lefttosolve2/open-math-agents` (`db57a046...`), `statements/mo-107437.lean`,
`proofs/mo-107437.lean`, `content/open_review.json`.

1. **Erratum Theorem (`mo107437_n1_degeneracy`):**
   `proofs/mo-107437.lean` (6 lines on `main`, after `tools/prooflen.py` overwrote the
   reviewed directed 4-cycle proof) instantiates `n = 1, A = 0`, where the `2 × 2` block
   matrix `M = [[B - A, -A], [A - B, D]]` is identically zero (`det(λI - M) = λ²`),
   yielding a double zero eigenvalue so `roots.erase 0` still contains `0`.

2. **Exact Routh–Hurwitz Factorization (`routh_hurwitz_root_product_identity` &
   `cycle_routh_hurwitz_scaled_factorization`):**
   For any complex quadratic `z² + (p₁ + i q₁) z + (p₂ + i q₂) = (z - z₁)(z - z₂)` with
   `z_j = x_j + i y_j`, the Routh–Hurwitz determinant satisfies the exact ring identity:
     `H := p₁² p₂ + p₁ q₁ q₂ - q₂² = x₁ * x₂ * ((x₁ + x₂)² + (y₁ - y₂)²)`.
   For the `2 × 2` Fourier block of ANY directed `n`-cycle `C_n` at eigenvalue
   `λ = (c + i s) / D` (`c² + s² = D²`, `c < D`), clearing `D⁴` gives:
     `H_scaled(c, s, D) = -2 * c * (D - c) * (2 * (c - D)² + D²)`.
   Hence for every directed cycle `C_n` (`n ≥ 2`):
   - `n = 2, 3` (`c < 0`): `H > 0` and `p₁ < 0`, so ALL nonzero eigenvalues satisfy `Re(z) > 0`.
   - `n = 4` (`c = 0`): exact non-degenerate directed 4-cycle eigenvector over `ℤ[i]` with
     `M(C₄) v = (-i) v`, `v ≠ 0`, `Re(-i) = 0`.
   - `n ≥ 5` (`c = cos(2π/n) > 0`): `H < 0`, forcing `x₁ * x₂ < 0`, so EVERY directed cycle
     `C_n` for `n ≥ 5` has an eigenvalue in the **strict open left half-plane** `Re(z) < 0`.
   We certify `C₅` explicitly over the exact algebraic number field `ℤ[√5]` (scaled by 4).
-/

@[expose] public section

namespace LtsErrata.DigraphSpectralDichotomy

/-- Exact Gaussian integers `re + im * i`. -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.one : GaussInt := ⟨1, 0⟩
def GaussInt.negI : GaussInt := ⟨0, -1⟩
def GaussInt.add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def GaussInt.sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def GaussInt.mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def GaussInt.ofInt (z : Int) : GaussInt := ⟨z, 0⟩

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    rwa [Int.neg_mul_neg] at hm

/-- Row sum `b_i = ∑_j A_{i,j}` and column sum `d_i = ∑_j A_{j,i}` for `n × n` integer matrices. -/
def rowSum (n : Nat) (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  (List.finRange n).foldl (fun acc j => acc + A i j) 0

def colSum (n : Nat) (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  (List.finRange n).foldl (fun acc j => acc + A j i) 0

/-- The `2n × 2n` MO-107437 block matrix `M = [[B - A, -A], [A - B, D]]` indexed by `Fin n ⊕ Fin n`. -/
def blockM (n : Nat) (A : Fin n → Fin n → Int) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Int
  | Sum.inl i, Sum.inl j => (if i = j then rowSum n A i else 0) - A i j
  | Sum.inl i, Sum.inr j => -A i j
  | Sum.inr i, Sum.inl j => A i j - (if i = j then rowSum n A i else 0)
  | Sum.inr i, Sum.inr j => if i = j then colSum n A i else 0

/-- Erratum E1: At `n = 1, A = 0` (the degenerate witness on LTS `main`), `blockM` is identically `0`,
so its `2 × 2` characteristic polynomial is `λ²` (double zero root). -/
theorem mo107437_n1_degeneracy :
    ∀ u v : Fin 1 ⊕ Fin 1, blockM 1 (fun _ _ => 0) u v = 0 := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => revert i j; decide
    | inr j => revert i j; decide
  | inr i =>
    cases v with
    | inl j => revert i j; decide
    | inr j => revert i j; decide

/-- Adjacency matrix of the directed `n`-cycle `C_n`: `A(i, j) = 1` iff `i = (j + 1) mod n`
(matching MO-107437's convention `a_{i,j} = 1` iff edge `(j, i) ∈ E`). -/
def cycleAdj (n : Nat) (i j : Fin n) : Int :=
  if i.val = (j.val + 1) % n then 1 else 0

def c4Adj : Fin 4 → Fin 4 → Int := cycleAdj 4

theorem c4_is_simple_zero_one :
    (∀ i j : Fin 4, c4Adj i j = 0 ∨ c4Adj i j = 1) ∧
    (∀ i : Fin 4, c4Adj i i = 0) ∧
    (∀ i : Fin 4, rowSum 4 c4Adj i = 1 ∧ colSum 4 c4Adj i = 1) := by
  decide

/-- Explicit `C_4` strongly-connected witness: `next4` advances along edges `j → (j+1) mod 4`. -/
def next4 (j : Fin 4) : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterFun f k (f x)

theorem c4_edges_valid : ∀ j : Fin 4, c4Adj (next4 j) j = 1 := by decide

theorem c4_strongly_connected_steps :
    ∀ u v : Fin 4, ∃ k : Nat, k < 4 ∧ iterFun next4 k u = v := by
  decide

/-- Apply `blockM 4 c4Adj` to a Gaussian-integer vector `v : Fin 4 ⊕ Fin 4 → GaussInt`. -/
def applyBlockM4 (v : Fin 4 ⊕ Fin 4 → GaussInt) (u : Fin 4 ⊕ Fin 4) : GaussInt :=
  let s1 := (List.finRange 4).foldl
    (fun acc j => GaussInt.add acc (GaussInt.mul (GaussInt.ofInt (blockM 4 c4Adj u (Sum.inl j))) (v (Sum.inl j))))
    GaussInt.zero
  (List.finRange 4).foldl
    (fun acc j => GaussInt.add acc (GaussInt.mul (GaussInt.ofInt (blockM 4 c4Adj u (Sum.inr j))) (v (Sum.inr j))))
    s1

/-- Exact eigenvector `v` of `M(C_4)` for eigenvalue `-i` (`λ = i` Fourier mode):
`w_k = (-i)^k`, `u_k = i * (-i)^k`. -/
def negIPow : Fin 4 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, -1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, 1⟩

def c4EigVec : Fin 4 ⊕ Fin 4 → GaussInt
  | Sum.inl k => GaussInt.mul ⟨0, 1⟩ (negIPow k)
  | Sum.inr k => negIPow k

/-- Non-degenerate directed 4-cycle certificate: `c4EigVec ≠ 0`, `M(C_4) * v = (-i) * v`,
with eigenvalue `-i ≠ 0` and `Re(-i) = 0`. -/
theorem directed_cycle4_eigenvalue_neg_i :
    c4EigVec (Sum.inr ⟨0, by decide⟩) ≠ GaussInt.zero ∧
    GaussInt.negI ≠ GaussInt.zero ∧
    GaussInt.negI.re = 0 ∧
    (∀ u : Fin 4 ⊕ Fin 4, applyBlockM4 c4EigVec u = GaussInt.mul GaussInt.negI (c4EigVec u)) := by
  refine ⟨by decide, by decide, rfl, ?_⟩
  intro u
  cases u with
  | inl i => revert i; decide
  | inr i => revert i; decide

/-!
## Universal Routh–Hurwitz Algebraic Identity & All-`n` Directed Cycle Stability Law
-/

/-- Exact Routh–Hurwitz determinant for `z² + (p₁ + i q₁) z + (p₂ + i q₂) = 0`. -/
def routhDet (p₁ q₁ p₂ q₂ : Int) : Int :=
  p₁ * p₁ * p₂ + p₁ * q₁ * q₂ - q₂ * q₂

/-- Universal algebraic identity: if `z₁ = x₁ + i y₁` and `z₂ = x₂ + i y₂` are the two roots
of `z² + (p₁ + i q₁) z + (p₂ + i q₂) = 0`, then:
  `routhDet p₁ q₁ p₂ q₂ = x₁ * x₂ * ((x₁ + x₂)² + (y₁ - y₂)²)`. -/
theorem routh_hurwitz_root_product_identity (x₁ y₁ x₂ y₂ : Int) :
    routhDet (-(x₁ + x₂)) (-(y₁ + y₂)) (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + x₂ * y₁) =
      x₁ * x₂ * ((x₁ + x₂) * (x₁ + x₂) + (y₁ - y₂) * (y₁ - y₂)) := by
  unfold routhDet
  grind

/-- Consequence 1 (Strict Left-Half-Plane Instability Criterion):
If `routhDet < 0`, it is IMPOSSIBLE for both roots to have `x₁ ≥ 0 ∧ x₂ ≥ 0`. -/
theorem routh_neg_forbids_nonneg_real_parts {x₁ y₁ x₂ y₂ : Int}
    (hneg : routhDet (-(x₁ + x₂)) (-(y₁ + y₂)) (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + x₂ * y₁) < 0) :
    ¬ (0 ≤ x₁ ∧ 0 ≤ x₂) := by
  rw [routh_hurwitz_root_product_identity] at hneg
  rintro ⟨hx1, hx2⟩
  have hsq : 0 ≤ (x₁ + x₂) * (x₁ + x₂) + (y₁ - y₂) * (y₁ - y₂) := by
    have a := int_sq_nonneg (x₁ + x₂)
    have b := int_sq_nonneg (y₁ - y₂)
    omega
  have hp : 0 ≤ x₁ * x₂ := Int.mul_nonneg hx1 hx2
  have hprod : 0 ≤ x₁ * x₂ * ((x₁ + x₂) * (x₁ + x₂) + (y₁ - y₂) * (y₁ - y₂)) :=
    Int.mul_nonneg hp hsq
  omega

/-- Consequence 2 (Strict Right-Half-Plane Stability Criterion):
If `routhDet > 0` and `x₁ + x₂ > 0` (i.e. `p₁ < 0`), then BOTH roots satisfy `x₁ > 0 ∧ x₂ > 0`. -/
theorem routh_pos_forces_pos_real_parts {x₁ y₁ x₂ y₂ : Int}
    (hpos : 0 < routhDet (-(x₁ + x₂)) (-(y₁ + y₂)) (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + x₂ * y₁))
    (hsum : 0 < x₁ + x₂) :
    0 < x₁ ∧ 0 < x₂ := by
  rw [routh_hurwitz_root_product_identity] at hpos
  have hsq : 0 ≤ (x₁ + x₂) * (x₁ + x₂) + (y₁ - y₂) * (y₁ - y₂) := by
    have a := int_sq_nonneg (x₁ + x₂)
    have b := int_sq_nonneg (y₁ - y₂)
    omega
  have hmul_pos : 0 < x₁ * x₂ := by
    by_cases hle : x₁ * x₂ ≤ 0
    · have : x₁ * x₂ * ((x₁ + x₂) * (x₁ + x₂) + (y₁ - y₂) * (y₁ - y₂)) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle hsq
      omega
    · omega
  by_cases hx1 : 0 < x₁
  · refine ⟨hx1, ?_⟩
    by_cases hx2 : 0 < x₂
    · exact hx2
    · have : x₁ * x₂ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  · have hx2 : 0 < x₂ := by omega
    have : x₁ * x₂ ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega

/-- Scaled exact integer Routh–Hurwitz factorization for ANY unit-circle point `(c/D, s/D)`
with `c² + s² = D²`:
  `routhDet (c - 2D) s (2 c (c - D)) (2 s (c - D)) = -2 * c * (D - c) * (2 * (c - D)² + D²)`. -/
theorem cycle_routh_hurwitz_scaled_factorization (c s D : Int) (hunit : c * c + s * s = D * D) :
    routhDet (c - 2 * D) s (2 * c * (c - D)) (2 * s * (c - D)) =
      -(2 * c * (D - c) * (2 * (c - D) * (c - D) + D * D)) := by
  unfold routhDet
  grind

/-- Complete 3-Regime Sign Dichotomy on the Unit Circle (`D > 0`, `c < D`):
1. `c < 0` → `routhDet > 0` (strictly RHP: `C₂` at `c = -D`, `C₃` at `c = -D/2`),
2. `c = 0` → `routhDet = 0` (critical imaginary axis: `C₄`),
3. `c > 0` → `routhDet < 0` (strict open LHP instability: EVERY `C_n`, `n ≥ 5`). -/
theorem cycle_routh_three_regime_dichotomy (c s D : Int)
    (hD : 0 < D) (hc : c < D) (hunit : c * c + s * s = D * D) :
    (c < 0 → 0 < routhDet (c - 2 * D) s (2 * c * (c - D)) (2 * s * (c - D))) ∧
    (c = 0 → routhDet (c - 2 * D) s (2 * c * (c - D)) (2 * s * (c - D)) = 0) ∧
    (0 < c → routhDet (c - 2 * D) s (2 * c * (c - D)) (2 * s * (c - D)) < 0) := by
  rw [cycle_routh_hurwitz_scaled_factorization c s D hunit]
  have hDc : 0 < D - c := by omega
  have hquad : 0 < 2 * (c - D) * (c - D) + D * D := by
    have h1 : 0 ≤ (c - D) * (c - D) := int_sq_nonneg (c - D)
    have h2 : 0 < D * D := Int.mul_pos hD hD
    have h3 : 2 * (c - D) * (c - D) = 2 * ((c - D) * (c - D)) := Int.mul_assoc 2 (c - D) (c - D)
    omega
  have hposFactor : 0 < 2 * (D - c) * (2 * (c - D) * (c - D) + D * D) :=
    Int.mul_pos (by omega) hquad
  have hrearr : 2 * c * (D - c) * (2 * (c - D) * (c - D) + D * D) =
      c * (2 * (D - c) * (2 * (c - D) * (c - D) + D * D)) := by
    grind
  refine ⟨?_, ?_, ?_⟩
  · intro hcn
    rw [hrearr]
    have hm : c * (2 * (D - c) * (2 * (c - D) * (c - D) + D * D)) < 0 := by
      have := Int.mul_pos (show 0 < -c by omega) hposFactor
      rw [Int.neg_mul] at this
      omega
    omega
  · intro hcz
    rw [hcz]
    simp
  · intro hcp
    rw [hrearr]
    have hm : 0 < c * (2 * (D - c) * (2 * (c - D) * (c - D) + D * D)) :=
      Int.mul_pos hcp hposFactor
    omega

/-- Exact `ℤ[√5]` arithmetic (`a + b√5`) certifying strict LHP instability of `C₅`. -/
structure Quad5 where
  a : Int
  b : Int
deriving DecidableEq, Repr

def Quad5.add (x y : Quad5) : Quad5 := ⟨x.a + y.a, x.b + y.b⟩
def Quad5.sub (x y : Quad5) : Quad5 := ⟨x.a - y.a, x.b - y.b⟩
def Quad5.neg (x : Quad5) : Quad5 := ⟨-x.a, -x.b⟩
def Quad5.mul (x y : Quad5) : Quad5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def Quad5.ofInt (z : Int) : Quad5 := ⟨z, 0⟩

def Quad5.isPos (x : Quad5) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 5 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 5 * x.b * x.b)

instance (x : Quad5) : Decidable x.isPos := by
  unfold Quad5.isPos
  infer_instance

/-- `c5Quad = 4 * cos(2π/5) = -1 + √5 ∈ ℤ[√5]`, satisfying `c₅² + 2 c₅ - 4 = 0`, `0 < c₅ < 4`,
and `-H₅ = 2 c₅ (4 - c₅)(2(c₅ - 4)² + 16) > 0` (so `H₅ < 0` strictly!). -/
def c5Quad : Quad5 := ⟨-1, 1⟩
def d5Quad : Quad5 := Quad5.ofInt 4

def h5NegQuad : Quad5 :=
  let diff := Quad5.sub d5Quad c5Quad
  let cSubD := Quad5.sub c5Quad d5Quad
  let quadFactor := Quad5.add (Quad5.mul (Quad5.ofInt 2) (Quad5.mul cSubD cSubD)) (Quad5.ofInt 16)
  Quad5.mul (Quad5.ofInt 2) (Quad5.mul c5Quad (Quad5.mul diff quadFactor))

theorem directed_cycle5_strict_lhp_certificate :
    Quad5.add (Quad5.mul c5Quad c5Quad) (Quad5.sub (Quad5.mul (Quad5.ofInt 2) c5Quad) (Quad5.ofInt 4))
      = Quad5.ofInt 0 ∧
    c5Quad.isPos ∧
    (Quad5.sub d5Quad c5Quad).isPos ∧
    h5NegQuad.isPos := by
  decide

end LtsErrata.DigraphSpectralDichotomy
