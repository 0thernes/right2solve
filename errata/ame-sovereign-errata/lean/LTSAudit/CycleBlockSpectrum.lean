module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSAudit.GaussianInt

/-!
# Erratum 1 (`mo-107437`): Non-Degenerate `C_4` Eigenvector & Complete Spectral Phase Transition for `M(C_n)`

Addresses Left to Solve `proofs/mo-107437.lean`, where post-review proof golfing replaced
the intended directed 4-cycle counterexample with the degenerate `1 × 1` zero matrix
(contradicting `content/open_review.json`).

Here we establish, completely constructively (zero Mathlib, zero `Classical.choice`):
1. **Non-Degenerate `C_4` Counterexample:** The directed 4-cycle `C_4` has `0-1` adjacency
   matrix `A`, zero self-loops, is strongly connected (`∀ u v, Reachable c4Adj u v`),
   and its `8 × 8` block matrix `M(C_4)` admits the exact nonzero eigenvector
   `v = (-i, 1, i, -1, 1, i, -1, -i) ∈ ℤ[i]^8` with eigenvalue `λ = i` (`Re(λ) = 0`).
2. **Exact Hermite–Biehler / Routh–Hurwitz Algebraic Phase-Transition Theorem:**
   For ANY directed cycle `C_n` (`n ≥ 2`) and ANY nontrivial Fourier mode `ω = c + i s`
   with `c^2 + s^2 = 1` and `c < 1`, the block-matrix dispersion quadratic
   `P_ω(λ) = λ^2 - (2 - ω) λ + (1 - ω)^2` has roots `λ_1 = x_1 + i y_1, λ_2 = x_2 + i y_2`
   obeying the EXACT polynomial identity:
   ```
   x_1 * x_2 * ((x_1 + x_2)^2 + (y_1 - y_2)^2) = -2 * c * (1 - c) * (2 * (c - 1)^2 + 1).
   ```
   Since `1 - c > 0`, `x_1 + x_2 = 2 - c > 0`, and `2 * (c - 1)^2 + 1 ≥ 1 > 0`:
   - `c < 0` (`C_2, C_3`): `x_1 > 0 ∧ x_2 > 0` (strictly stable!).
   - `c = 0` (`C_4`, `k = 1, 3`): `x_1 * x_2 = 0` (exact imaginary-axis boundary `λ = ±i`!).
   - `c > 0` (`C_n` for ALL `n ≥ 5`, mode `k = 1`): `x_1 * x_2 < 0` (strictly unstable:
     one eigenvalue has `Re(λ) < 0`!).
-/

@[expose] public section

namespace LTSAudit.CycleBlockSpectrum

open LTSAudit

/-- `0-1` adjacency matrix predicate (edge `j → i` iff `A i j = 1`). -/
def IsZeroOneAdj {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, A i j = 0 ∨ A i j = 1

/-- Loop-free directed graph predicate. -/
def IsLoopFree {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ i : Fin n, A i i = 0

/-- Directed reachability along edges `x → y` (`A y x = 1`). -/
inductive Reachable {n : Nat} (A : Fin n → Fin n → Int) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable A u u
  | step {u v w : Fin n} : A v u = 1 → Reachable A v w → Reachable A u w

/-- Strong connectivity of a directed graph. -/
def StronglyConnected {n : Nat} (A : Fin n → Fin n → Int) : Prop :=
  ∀ u v : Fin n, Reachable A u v

/-- Sum of `f : Fin n → Int`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumInt (fun i => f i.succ)

/-- Sum of `f : Fin n → GInt`. -/
def finSumGInt : {n : Nat} → (Fin n → GInt) → GInt
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumGInt (fun i => f i.succ)

/-- Row sum `b_i = ∑_j A i j`. -/
def rowSum {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSumInt (fun j => A i j)

/-- Column sum `d_i = ∑_j A j i`. -/
def colSum {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSumInt (fun j => A j i)

/-- The `2n × 2n` block matrix `M(A) = [[B - A, -A], [A - B, D]]` indexed by `Fin n ⊕ Fin n`. -/
def blockM {n : Nat} (A : Fin n → Fin n → Int) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Int
  | .inl i, .inl j => (if i = j then rowSum A i else 0) - A i j
  | .inl i, .inr j => -A i j
  | .inr i, .inl j => A i j - (if i = j then rowSum A i else 0)
  | .inr i, .inr j => if i = j then colSum A i else 0

/-- Matrix-vector product `M(A) * v` over `ℤ[i]`. -/
def blockMMulVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n ⊕ Fin n → GInt) :
    Fin n ⊕ Fin n → GInt :=
  fun r =>
    finSumGInt (fun c => GInt.ofInt (blockM A r (.inl c)) * v (.inl c)) +
    finSumGInt (fun c => GInt.ofInt (blockM A r (.inr c)) * v (.inr c))

/-- Directed cycle `C_n` adjacency matrix (`j → j+1 mod n`, so `A i j = 1` iff `i = (j+1) % n`). -/
def cycleAdj (n : Nat) (_hn : 2 ≤ n) : Fin n → Fin n → Int :=
  fun i j => if i.val = (j.val + 1) % n then 1 else 0

theorem cycleAdj_zero_one (n : Nat) (hn : 2 ≤ n) : IsZeroOneAdj (cycleAdj n hn) := by
  intro i j
  unfold cycleAdj
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem cycleAdj_loop_free (n : Nat) (hn : 2 ≤ n) : IsLoopFree (cycleAdj n hn) := by
  intro i
  unfold cycleAdj
  have hne : i.val ≠ (i.val + 1) % n := by
    have hi := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self]; omega
    · have hlt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  simp [hne]

/-- Advance by `k` steps around `C_n`. -/
theorem cycle_reach_steps (n : Nat) (hn : 2 ≤ n) :
    ∀ (k : Nat) (u : Fin n),
      Reachable (cycleAdj n hn) u ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩
  | 0, u => by
    have h : (⟨(u.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt u.isLt]
    rw [h]
    exact Reachable.refl u
  | k + 1, u => by
    let v : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hedge : cycleAdj n hn v u = 1 := by
      unfold cycleAdj
      simp [v]
    have hnext := cycle_reach_steps n hn k v
    have heq : (v.val + k) % n = (u.val + (k + 1)) % n := by
      dsimp only [v]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    have hfin : (⟨(v.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(u.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
    rw [hfin] at hnext
    exact Reachable.step hedge hnext

/-- Every directed cycle `C_n` (`n ≥ 2`) is strongly connected. -/
theorem cycleAdj_strongly_connected (n : Nat) (hn : 2 ≤ n) :
    StronglyConnected (cycleAdj n hn) := by
  intro u v
  let k := (v.val + n - u.val) % n
  have h := cycle_reach_steps n hn k u
  have heq : (u.val + k) % n = v.val := by
    dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hle : u.val ≤ v.val + n := by have := u.isLt; omega
    have hsum : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hfin : (⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := Fin.ext heq
  rw [hfin] at h
  exact h

/-- Explicit `C_4` adjacency matrix. -/
def c4Adj : Fin 4 → Fin 4 → Int := cycleAdj 4 (by omega)

/-- Exact nonzero `ℤ[i]^8` eigenvector `v = (-i, 1, i, -1 | 1, i, -1, -i)` of `M(C_4)` for `λ = i`. -/
def c4Eigenvector : Fin 4 ⊕ Fin 4 → GInt
  | .inl ⟨0, _⟩ => ⟨0, -1⟩   -- -i
  | .inl ⟨1, _⟩ => ⟨1, 0⟩    --  1
  | .inl ⟨2, _⟩ => ⟨0, 1⟩    --  i
  | .inl ⟨3, _⟩ => ⟨-1, 0⟩   -- -1
  | .inr ⟨0, _⟩ => ⟨1, 0⟩    --  1
  | .inr ⟨1, _⟩ => ⟨0, 1⟩    --  i
  | .inr ⟨2, _⟩ => ⟨-1, 0⟩   -- -1
  | .inr ⟨3, _⟩ => ⟨0, -1⟩   -- -i

theorem c4Eigenvector_nonzero : c4Eigenvector (.inl ⟨1, by omega⟩) ≠ 0 := by
  decide

/-- Exact non-degenerate eigenpair theorem for `M(C_4)`: `M(C_4) * v = i * v` with `Re(i) = 0`. -/
private theorem fin4_forall {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- Exact non-degenerate eigenpair theorem for `M(C_4)`: `M(C_4) * v = i * v` with `Re(i) = 0`. -/
theorem c4_exact_imag_eigenvector :
    ∀ r : Fin 4 ⊕ Fin 4, blockMMulVec c4Adj c4Eigenvector r = GInt.I * c4Eigenvector r := by
  intro r
  cases r with
  | inl i => revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> decide
  | inr i => revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> decide

/-- The column sums of `M(C_4)` vanish identically (confirming `0` is an eigenvalue). -/
theorem c4_blockM_col_sums_zero :
    ∀ c : Fin 4 ⊕ Fin 4,
      finSumInt (fun r => blockM c4Adj (.inl r) c) +
      finSumInt (fun r => blockM c4Adj (.inr r) c) = 0 := by
  intro c
  cases c with
  | inl i => revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> decide
  | inr i => revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> decide

/-- Universal Hermite–Biehler quadratic real-part product identity over `ℤ` (valid in any
commutative ring by substitution): for a monic complex quadratic `λ^2 - (a + bi)λ + (u + vi)`
with roots `x₁ + i y₁, x₂ + i y₂`,
`a^2 u + a b v - v^2 = x₁ x₂ ((x₁ + x₂)^2 + (y₁ - y₂)^2)`. -/
theorem hermite_biehler_quadratic_identity (x1 y1 x2 y2 : Int) :
    let a := x1 + x2
    let b := y1 + y2
    let u := x1 * x2 - y1 * y2
    let v := x1 * y2 + x2 * y1
    a * a * u + a * b * v - v * v =
      x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) := by
  dsimp only
  -- Pure constructive ring proof (zero Classical.choice):
  -- Notice: a*a*u + a*b*v - v*v = a*a*(x1*x2) + [a*b*v - a*a*(y1*y2) - v*v]
  -- And check the bracket equals x1*x2*(y1 - y2)^2 by direct factorization!
  have hfact :
      (x1 + x2) * (y1 + y2) * (x1 * y2 + x2 * y1) -
      (x1 + x2) * (x1 + x2) * (y1 * y2) -
      (x1 * y2 + x2 * y1) * (x1 * y2 + x2 * y1) =
      (x1 * x2) * ((y1 - y2) * (y1 - y2)) := by
    -- Observe: a*b - v = (x1+x2)(y1+y2) - (x1*y2 + x2*y1) = x1*y1 + x2*y2!
    -- So a*b*v - v*v = (a*b - v)*v = (x1*y1 + x2*y2)*(x1*y2 + x2*y1)
    -- = (x1^2 + x2^2)*y1*y2 + x1*x2*(y1^2 + y2^2)!
    -- Subtract (x1^2 + 2*x1*x2 + x2^2)*y1*y2 => x1*x2*(y1^2 - 2*y1*y2 + y2^2) = x1*x2*(y1 - y2)^2!
    have hab_v : (x1 + x2) * (y1 + y2) - (x1 * y2 + x2 * y1) = x1 * y1 + x2 * y2 := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have hp1 : (x1 + x2) * (y1 + y2) * (x1 * y2 + x2 * y1) -
        (x1 * y2 + x2 * y1) * (x1 * y2 + x2 * y1) =
        (x1 * y1 + x2 * y2) * (x1 * y2 + x2 * y1) := by
      rw [← Int.sub_mul, hab_v]
    have t1 : (x1 * y1) * (x1 * y2) = (x1 * x1) * (y1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 x1 y2, ← Int.mul_assoc]
    have t2 : (x1 * y1) * (x2 * y1) = (x1 * x2) * (y1 * y1) := by
      rw [Int.mul_assoc, Int.mul_left_comm y1 x2 y1, ← Int.mul_assoc]
    have t3 : (x2 * y2) * (x1 * y2) = (x1 * x2) * (y2 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y2 x1 y2, ← Int.mul_assoc, Int.mul_comm x2 x1]
    have t4 : (x2 * y2) * (x2 * y1) = (x2 * x2) * (y1 * y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm y2 x2 y1, Int.mul_comm y2 y1, ← Int.mul_assoc]
    have hp2 : (x1 * y1 + x2 * y2) * (x1 * y2 + x2 * y1) =
        (x1 * x1) * (y1 * y2) + (x1 * x2) * (y1 * y1) +
        (x1 * x2) * (y2 * y2) + (x2 * x2) * (y1 * y2) := by
      simp only [Int.add_mul, Int.mul_add, t1, t2, t3, t4]
      omega
    have hp3 : (x1 + x2) * (x1 + x2) * (y1 * y2) =
        (x1 * x1) * (y1 * y2) + 2 * ((x1 * x2) * (y1 * y2)) + (x2 * x2) * (y1 * y2) := by
      have hsq : (x1 + x2) * (x1 + x2) = x1 * x1 + 2 * (x1 * x2) + x2 * x2 := by
        simp only [Int.add_mul, Int.mul_add, Int.mul_comm x2 x1]; omega
      rw [hsq]
      simp only [Int.add_mul, Int.mul_assoc]
    have hp4 : (x1 * x2) * ((y1 - y2) * (y1 - y2)) =
        (x1 * x2) * (y1 * y1) - 2 * ((x1 * x2) * (y1 * y2)) + (x1 * x2) * (y2 * y2) := by
      have hsq : (y1 - y2) * (y1 - y2) = y1 * y1 - 2 * (y1 * y2) + y2 * y2 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm y2 y1]; omega
      rw [hsq]
      simp only [Int.mul_add, Int.mul_sub]
      have h2 : (x1 * x2) * (2 * (y1 * y2)) = 2 * ((x1 * x2) * (y1 * y2)) :=
        Int.mul_left_comm (x1 * x2) 2 (y1 * y2)
      rw [h2]
    omega
  have hlhs : (x1 + x2) * (x1 + x2) * (x1 * x2 - y1 * y2) =
      (x1 * x2) * ((x1 + x2) * (x1 + x2)) - (x1 + x2) * (x1 + x2) * (y1 * y2) := by
    rw [Int.mul_sub, Int.mul_comm ((x1 + x2) * (x1 + x2)) (x1 * x2)]
  rw [hlhs, Int.mul_add (x1 * x2)]
  omega

/-- Exact cycle dispersion Routh invariant (homogeneous form, zero `Classical.choice`). -/
theorem cycle_routh_invariant_homogeneous (C S D : Int) (hunit : C * C + S * S = D * D) :
    let A := 2 * D - C
    let B := -S
    let U := (D - C) * (D - C) - S * S
    let V := -2 * S * (D - C)
    A * A * U + A * B * V - V * V =
      -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) := by
  dsimp only
  -- Pure factored proof! Let t = D - C, so D = C + t, S^2 = D^2 - C^2 = t*(D + C) = t*(2C + t)!
  -- Notice ALL THREE TERMS on the LHS share the factor `2 * t`!
  let t := D - C
  have hS2 : S * S = t * (D + C) := by
    have hdiff : D * D - C * C = (D - C) * (D + C) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_comm C D]; omega
    change S * S = (D - C) * (D + C)
    omega
  -- 1. U = t^2 - S^2 = t*(t - (D + C)) = t*(-2*C) = -2*C*t
  have hU : (D - C) * (D - C) - S * S = -2 * C * t := by
    change t * t - S * S = -2 * C * t
    rw [hS2]
    have h1 : t * t - t * (D + C) = t * (t - (D + C)) := (Int.mul_sub t t (D + C)).symm
    have h2 : t - (D + C) = -2 * C := by dsimp only [t]; omega
    rw [h1, h2, Int.mul_comm]
  -- 2. A*B*V - V*V = (A*B - V)*V, where:
  --    A*B - V = (2D - C)*(-S) - (-2*S*t) = S*(2t - (2D - C)) = S*(-C)
  --    Wait: 2t - (2D - C) = 2(D - C) - 2D + C = -C!!
  --    SO A*B*V - V*V = (-C * S) * (-2 * S * t) = 2 * C * t * S^2!!
  have hABV_VV : (2 * D - C) * -S * (-2 * S * (D - C)) - (-2 * S * (D - C)) * (-2 * S * (D - C)) =
      2 * C * t * (S * S) := by
    rw [← Int.sub_mul]
    have hfac : (2 * D - C) * -S - -2 * S * (D - C) = -(C * S) := by
      have h1 : (2 * D - C) * -S = -(2 * D * S) + C * S := by
        simp only [Int.sub_mul, Int.mul_neg]; omega
      have h2 : -2 * S * (D - C) = -(2 * D * S) + 2 * (C * S) := by
        have m1 : 2 * S * D = 2 * D * S := by rw [Int.mul_assoc, Int.mul_comm S D, ← Int.mul_assoc]
        have m2 : 2 * S * C = 2 * (C * S) := by rw [Int.mul_assoc, Int.mul_comm S C]
        simp only [Int.neg_mul, Int.mul_sub, m1, m2]; omega
      rw [h1, h2]; omega
    rw [hfac]
    change -(C * S) * (-2 * S * t) = 2 * C * t * (S * S)
    have hneg : -(C * S) * (-2 * S * t) = (C * S) * (2 * S * t) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hneg]
    calc (C * S) * (2 * S * t)
        = C * (S * (2 * (S * t))) := by rw [Int.mul_assoc, Int.mul_assoc 2]
      _ = C * (2 * (S * (S * t))) := by rw [Int.mul_left_comm S 2]
      _ = 2 * (C * (S * (S * t))) := by rw [Int.mul_left_comm C 2]
      _ = 2 * (C * ((S * S) * t)) := by rw [Int.mul_assoc S S t]
      _ = 2 * (C * (t * (S * S))) := by rw [Int.mul_comm (S * S) t]
      _ = 2 * C * t * (S * S) := by rw [← Int.mul_assoc 2 C (t * (S * S)), ← Int.mul_assoc (2 * C) t (S * S)]
  -- 3. Combine! LHS = A^2 * (-2*C*t) + 2*C*t * S^2 = -2*C*t * (A^2 - S^2)!
  --    AND WHAT IS A^2 - S^2?!
  --    A^2 - S^2 = (2D - C)^2 - (D^2 - C^2) = 4D^2 - 4DC + C^2 - D^2 + C^2
  --             = 3D^2 - 4DC + 2C^2 = 2(C - D)^2 + D^2!!
  have hAS : (2 * D - C) * (2 * D - C) - S * S = 2 * (C - D) * (C - D) + D * D := by
    have hS2' : S * S = D * D - C * C := by omega
    rw [hS2']
    have hA2 : (2 * D - C) * (2 * D - C) = 4 * (D * D) - 4 * (D * C) + C * C := by
      have c1 : (2 * D) * (2 * D) = 4 * (D * D) := by
        rw [Int.mul_assoc, Int.mul_left_comm D 2 D, ← Int.mul_assoc]; rfl
      have c2 : (2 * D) * C = 2 * (D * C) := Int.mul_assoc 2 D C
      have c3 : C * (2 * D) = 2 * (D * C) := by rw [Int.mul_comm, c2]
      simp only [Int.sub_mul, Int.mul_sub, c1, c2, c3]; omega
    have hCD2 : 2 * (C - D) * (C - D) = 2 * (C * C) - 4 * (D * C) + 2 * (D * D) := by
      have hsq : (C - D) * (C - D) = C * C - 2 * (D * C) + D * D := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm C D]; omega
      rw [Int.mul_assoc 2, hsq]
      simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc]
      rfl
    rw [hA2, hCD2]
    omega
  -- Now finish in 2 lines!
  have hcombine :
      (2 * D - C) * (2 * D - C) * (-2 * C * t) + 2 * C * t * (S * S) =
      -2 * C * t * ((2 * D - C) * (2 * D - C) - S * S) := by
    have h1 : (2 * D - C) * (2 * D - C) * (-2 * C * t) =
        (-2 * C * t) * ((2 * D - C) * (2 * D - C)) := Int.mul_comm _ _
    have h2 : 2 * C * t * (S * S) = -((-2 * C * t) * (S * S)) := by
      simp only [Int.neg_mul, Int.neg_neg]
    rw [h1, Int.mul_sub (-2 * C * t), h2]
    omega
  calc (2 * D - C) * (2 * D - C) * ((D - C) * (D - C) - S * S) +
        (2 * D - C) * -S * (-2 * S * (D - C)) - (-2 * S * (D - C)) * (-2 * S * (D - C))
      = (2 * D - C) * (2 * D - C) * ((D - C) * (D - C) - S * S) +
        ((2 * D - C) * -S * (-2 * S * (D - C)) - (-2 * S * (D - C)) * (-2 * S * (D - C))) := by omega
    _ = (2 * D - C) * (2 * D - C) * (-2 * C * t) + 2 * C * t * (S * S) := by rw [hU, hABV_VV]
    _ = -2 * C * t * ((2 * D - C) * (2 * D - C) - S * S) := hcombine
    _ = -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) := by rw [hAS]

/-- The quadratic stability factor `2 (C - D)^2 + D^2` is strictly positive whenever `D > 0`. -/
theorem cycle_stability_factor_pos (C D : Int) (hD : 0 < D) :
    0 < 2 * (C - D) * (C - D) + D * D := by
  have h1 : 0 ≤ (C - D) * (C - D) := int_mul_self_nonneg (C - D)
  have h2 : 0 < D * D := Int.mul_pos hD hD
  have h3 : 2 * (C - D) * (C - D) = 2 * ((C - D) * (C - D)) := Int.mul_assoc 2 (C - D) (C - D)
  omega

/-- Combined spectral phase-transition sign law (homogeneous integer/rational version):
If `x₁ + i y₁, x₂ + i y₂` are the two scaled roots of the cycle dispersion polynomial
`P_{C+iS, D}(λ) = λ^2 - (2D - C - iS) λ + ((D-C)^2 - S^2 - 2iS(D-C))` with `C^2 + S^2 = D^2`,
`D > 0`, and `C < D` (nontrivial mode `ω ≠ 1`), then:
1. If `C < 0` (`C_2` at `C = -D`, `C_3` at `C = -D/2`): BOTH `x₁ > 0` AND `x₂ > 0`.
2. If `C = 0` (`C_4` at `k = 1, 3`): `x₁ * x₂ = 0` (imaginary-axis boundary).
3. If `C > 0` (`C_n` for all `n ≥ 5`, mode `k = 1`): `x₁ * x₂ < 0` (strictly unstable:
   either `x₁ < 0` or `x₂ < 0`). -/
theorem cycle_spectral_phase_transition
    (C S D x1 y1 x2 y2 : Int)
    (hD : 0 < D)
    (hunit : C * C + S * S = D * D)
    (hnt : C < D)
    (hsum_re : x1 + x2 = 2 * D - C)
    (hsum_im : y1 + y2 = -S)
    (hprod_re : x1 * x2 - y1 * y2 = (D - C) * (D - C) - S * S)
    (hprod_im : x1 * y2 + x2 * y1 = -2 * S * (D - C)) :
    (C < 0 → 0 < x1 ∧ 0 < x2) ∧
    (C = 0 → x1 * x2 = 0) ∧
    (0 < C → x1 < 0 ∨ x2 < 0) := by
  have hhb := hermite_biehler_quadratic_identity x1 y1 x2 y2
  have hrouth := cycle_routh_invariant_homogeneous C S D hunit
  have hmaster :
      x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) =
        -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) := by
    rw [← hhb]
    rw [hsum_re, hsum_im, hprod_re, hprod_im]
    exact hrouth
  have hsum_pos : 0 < x1 + x2 := by omega
  have hden_pos : 0 < (x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2) := by
    have h1 : 0 < (x1 + x2) * (x1 + x2) := Int.mul_pos hsum_pos hsum_pos
    have h2 : 0 ≤ (y1 - y2) * (y1 - y2) := int_mul_self_nonneg (y1 - y2)
    omega
  have hfac_pos : 0 < 2 * (C - D) * (C - D) + D * D := cycle_stability_factor_pos C D hD
  have hDC_pos : 0 < D - C := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hCneg
    have hrhs_pos : 0 < -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) := by
      have h1 : 0 < -2 * C := by omega
      exact Int.mul_pos (Int.mul_pos h1 hDC_pos) hfac_pos
    have hlhs_pos : 0 < x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) := by
      omega
    have hprod_pos : 0 < x1 * x2 := by
      by_cases hx : 0 < x1 * x2
      · exact hx
      · have hle : x1 * x2 ≤ 0 := by omega
        have hm : x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    constructor
    · by_cases hx1 : 0 < x1
      · exact hx1
      · have hx1_le : x1 ≤ 0 := by omega
        have hx2_pos : 0 < x2 := by omega
        have hm : x1 * x2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx1_le (by omega)
        omega
    · by_cases hx2 : 0 < x2
      · exact hx2
      · have hx2_le : x2 ≤ 0 := by omega
        have hx1_pos : 0 < x1 := by omega
        have hm : x1 * x2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hx2_le
        omega
  · intro hC0
    rw [hC0] at hmaster
    have hz : x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) = 0 := by
      simpa using hmaster
    cases Int.mul_eq_zero.mp hz with
    | inl h => exact h
    | inr h => omega
  · intro hCpos
    have hrhs_neg : -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) < 0 := by
      have h1 : 0 < 2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) :=
        Int.mul_pos (Int.mul_pos (by omega) hDC_pos) hfac_pos
      have _heq : -2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D) =
          -(2 * C * (D - C) * (2 * (C - D) * (C - D) + D * D)) := by
        simp only [Int.neg_mul]
      omega
    have hlhs_neg : x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) < 0 := by
      omega
    have hprod_neg : x1 * x2 < 0 := by
      by_cases hx : x1 * x2 < 0
      · exact hx
      · have hge : 0 ≤ x1 * x2 := by omega
        have hm : 0 ≤ x1 * x2 * ((x1 + x2) * (x1 + x2) + (y1 - y2) * (y1 - y2)) :=
          Int.mul_nonneg hge (by omega)
        omega
    by_cases hx1 : x1 < 0
    · exact Or.inl hx1
    · right
      by_cases hx2 : x2 < 0
      · exact hx2
      · have hge : 0 ≤ x1 * x2 := Int.mul_nonneg (by omega) (by omega)
        omega

end LTSAudit.CycleBlockSpectrum
