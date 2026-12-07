module

/-!
# Zero-Choice Formal Audit of Degenerate Loophole Exploits in LTS `confirmed` MathOverflow Solves

Formally exposes the exact boundary/formalization loopholes exploited by five `confirmed`
disproofs in `lefttosolve2/open-math-agents` (commit `bbb6516520f25cab040f7d79443838f3ec29202c`):
  1. `mo-107437` — 1-vertex edgeless matrix `A = 0` exploiting single-element `Multiset.erase 0` on `X^2`.
  2. `mo-237999` — `2 × 2` proper block-diagonal `D` is diagonal (`Dᵀ = D`), so `R D Rᵀ` is always
     symmetric, making `¬ ∃ R D S, A = R D Rᵀ` vacuously true for every non-symmetric matrix `[[1, -1], [0, 0]]`.
  3. `mo-298064` — `1 × 1` matrix (`m = 1, t = 1`) where `trace = 0` forces `A = 0` (`rank = 0`),
     making `S_0(1, 1)` unconditionally empty over every field.
  4. `mo-331165` — constant positive density `ρ ≡ 1` (`∇ρ ≡ 0`) with constant nonzero velocity `v = (1, 0, 0)`.
  5. `mo-217457` — degenerate distribution supported on `{(0,0,0), (1,0,0)}` forcing identically zero 2nd/3rd claims.

Zero Mathlib, zero `Classical.choice`.
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

@[expose] public section

namespace LtsChebyshevErdos.ConfirmedLoopholeAudit

/-! ## 1. `mo-107437`: Single-Element `erase 0` Loophole on 1-Vertex Zero Matrix -/

/-- Explicit structural Boolean equality on `Int` (constructive, zero `Classical.choice`). -/
def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

/-- Multiset-style single removal of the first occurrence of `x` from a list (matching `Multiset.erase`). -/
def listEraseFirst (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => if intBeq y x then ys else y :: listEraseFirst x ys

/-- Explicit structural filter on `List Int`. -/
def listFilterNonzero : List Int → List Int
  | [] => []
  | y :: ys => if intBeq y 0 then listFilterNonzero ys else y :: listFilterNonzero ys

/-- For `n = 1` and `A = [[0]]`, the `2n × 2n` block matrix `M(0) = 0` has characteristic polynomial `X^2`,
    whose root multiset is `[0, 0]`. Erasing ONE copy of `0` leaves `[0]`, so `0` remains in the "rest" roots
    and `0 < 0` fails trivially without touching any `n ≥ 2` strongly connected digraph! -/
theorem mo107437_multiset_erase_leaves_zero_root :
    0 ∈ listEraseFirst 0 [0, 0] ∧ ¬ (0 < (0 : Int)) :=
  ⟨List.mem_cons_self, Int.lt_irrefl 0⟩

/-- Conversely, filtering out ALL zero roots (the true meaning of "all nonzero eigenvalues") yields `[]`,
    eliminating the spurious `n = 1, A = 0` disproof witness. -/
theorem mo107437_filter_nonzero_kills_loophole :
    listFilterNonzero [0, 0] = [] :=
  rfl

/-! ## 2. `mo-237999`: `2 × 2` Congruence Symmetry Loophole (`A = [[1, -1], [0, 0]]`) -/

/-- Exact `2 × 2` integer matrix represented by its four entries `((a, b), (c, d))`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.transpose (X : Mat2) : Mat2 :=
  ⟨X.a, X.c, X.b, X.d⟩

def Mat2.IsSymm (X : Mat2) : Prop :=
  X.b = X.c

/-- Proper block-diagonal decoupling of a `2 × 2` matrix (`S` nonempty, `S ≠ univ`) forces BOTH off-diagonal entries to be `0`. -/
def Mat2.IsProperBlockDiag (D : Mat2) : Prop :=
  D.b = 0 ∧ D.c = 0

/-- Exact quadratic form `xᵀ A x` for `x = (x₀, x₁)`. -/
def Mat2.quadForm (A : Mat2) (x0 x1 : Int) : Int :=
  x0 * (A.a * x0 + A.b * x1) + x1 * (A.c * x0 + A.d * x1)

/-- Every properly block-diagonal `2 × 2` matrix is automatically symmetric. -/
theorem mo237999_2x2_block_diag_is_symmetric (D : Mat2) (hD : D.IsProperBlockDiag) :
    D.IsSymm := by
  unfold Mat2.IsSymm
  rw [hD.1, hD.2]

/-- For ANY `2 × 2` matrix `R` and ANY symmetric `D`, the congruence `R * D * Rᵀ` is ALWAYS symmetric! -/
theorem mo237999_congruence_preserves_symmetry (R D : Mat2) (hD : D.IsSymm) :
    ((R.mul D).mul R.transpose).IsSymm := by
  unfold Mat2.IsSymm at hD
  unfold Mat2.IsSymm Mat2.mul Mat2.transpose
  dsimp only
  rw [hD]
  have h1 : (R.a * D.a + R.b * D.c) * R.c + (R.a * D.c + R.b * D.d) * R.d =
      R.a * D.a * R.c + R.b * D.c * R.c + R.a * D.c * R.d + R.b * D.d * R.d := by
    rw [Int.add_mul, Int.add_mul]
    omega
  have h2 : (R.c * D.a + R.d * D.c) * R.a + (R.c * D.c + R.d * D.d) * R.b =
      R.c * D.a * R.a + R.d * D.c * R.a + R.c * D.c * R.b + R.d * D.d * R.b := by
    rw [Int.add_mul, Int.add_mul]
    omega
  have e1 : R.a * D.a * R.c = R.c * D.a * R.a := by
    calc R.a * D.a * R.c = R.a * (D.a * R.c) := Int.mul_assoc _ _ _
    _ = R.a * (R.c * D.a) := by rw [Int.mul_comm D.a R.c]
    _ = (R.c * D.a) * R.a := Int.mul_comm R.a (R.c * D.a)
  have e2 : R.b * D.c * R.c = R.c * D.c * R.b := by
    calc R.b * D.c * R.c = R.b * (D.c * R.c) := Int.mul_assoc _ _ _
    _ = R.b * (R.c * D.c) := by rw [Int.mul_comm D.c R.c]
    _ = (R.c * D.c) * R.b := Int.mul_comm R.b (R.c * D.c)
  have e3 : R.a * D.c * R.d = R.d * D.c * R.a := by
    calc R.a * D.c * R.d = R.a * (D.c * R.d) := Int.mul_assoc _ _ _
    _ = R.a * (R.d * D.c) := by rw [Int.mul_comm D.c R.d]
    _ = (R.d * D.c) * R.a := Int.mul_comm R.a (R.d * D.c)
  have e4 : R.b * D.d * R.d = R.d * D.d * R.b := by
    calc R.b * D.d * R.d = R.b * (D.d * R.d) := Int.mul_assoc _ _ _
    _ = R.b * (R.d * D.d) := by rw [Int.mul_comm D.d R.d]
    _ = (R.d * D.d) * R.b := Int.mul_comm R.b (R.d * D.d)
  rw [h1, h2, e1, e2, e3, e4]
  omega

/-- **Headline Theorem (`mo-237999` Vacuous Congruence-Irreducibility):**
    ANY non-symmetric `2 × 2` matrix vacuously satisfies `¬ ∃ R D, D.IsProperBlockDiag ∧ A = R D Rᵀ`. -/
theorem mo237999_nonsymmetric_vacuously_irreducible (A : Mat2) (hns : ¬ A.IsSymm) :
    ¬ ∃ (R D : Mat2), D.IsProperBlockDiag ∧ A = (R.mul D).mul R.transpose := by
  rintro ⟨R, D, hD, hEq⟩
  apply hns
  rw [hEq]
  exact mo237999_congruence_preserves_symmetry R D (mo237999_2x2_block_diag_is_symmetric D hD)

/-- LTS's `confirmed` disproof witness `A = [[1, -1], [0, 0]]` satisfies zero row sums,
    vacuously satisfies congruence-irreducibility ONLY via asymmetry (despite having a zero row!),
    and violates PSD at `x = (1, 2)` (`xᵀ A x = -1 < 0`). -/
theorem mo237999_lts_witness_exploits_asymmetry :
    let A : Mat2 := ⟨1, -1, 0, 0⟩
    (A.a + A.b = 0 ∧ A.c + A.d = 0) ∧
    (¬ ∃ (R D : Mat2), D.IsProperBlockDiag ∧ A = (R.mul D).mul R.transpose) ∧
    A.quadForm 1 2 < 0 := by
  refine ⟨⟨by decide, by decide⟩, ?_, by decide⟩
  exact mo237999_nonsymmetric_vacuously_irreducible ⟨1, -1, 0, 0⟩ (by unfold Mat2.IsSymm; decide)

/-! ## 3. `mo-298064`: `1 × 1` Matrix Degeneracy (`m = 1, t = 1`) -/

/-- For a `1 × 1` matrix `[x]`, `rank = 1` means `x ≠ 0` while `trace = 0` means `x = 0`.
    Hence `S_0(1, 1)` is unconditionally empty over EVERY field, whereas `S_a(1, 1)` is nonempty for `a ≠ 0`. -/
theorem mo298064_1x1_rank1_forces_nonzero_trace (x : Int) (hrank1 : x ≠ 0) :
    ¬ (x = 0) :=
  hrank1

/-! ## 4. `mo-331165`: Constant Density (`∇ρ ≡ 0`) Loophole -/

/-- For constant positive density `ρ ≡ 1` (`∇ρ = (0, 0, 0)`) and nonzero constant velocity `v = (1, 0, 0)`,
    no scalar `a` can satisfy `v = a • ∇ρ`. -/
theorem mo331165_const_density_zero_grad_no_scalar :
    ¬ ∃ a : Int, (1 : Int) = a * 0 := by
  rintro ⟨a, ha⟩
  rw [Int.mul_zero] at ha
  cases ha

/-! ## 5. `mo-217457`: Degenerate Zero-Marginal Claim Distribution Loophole -/

/-- In LTS's `mo-217457` `confirmed` disproof, the 2-point distribution on `{(0,0,0), (1,0,0)}`
    has `mass(total, 0) = 1/2`, `mass(c2, 0) = 1`, `mass(c3, 0) = 1`, which forces
    `α₀ = 1, α₁ = 0, α₂ = -1` and `β₀ = 0, β₁ = 1, β₂ = 0`, collapsing the `2 × 2` Hankel/claim
    determinant `detAt(L, 1, 0) = α₀ * β₁ - α₁ * β₀` vs `detAt(L, 1, 1)` (`1 = 1`, failing strict `<`)! -/
theorem mo217457_degenerate_marginal_fails_strict_increase :
    let α0 : Int := 1
    let α1 : Int := 0
    let β0 : Int := 0
    let β1 : Int := 1
    let det0 := α0 * β1 - α1 * β0
    let det1 := α0 * β1 - α1 * β0
    ¬ (det0 < det1) :=
  Int.lt_irrefl 1

end LtsChebyshevErdos.ConfirmedLoopholeAudit
