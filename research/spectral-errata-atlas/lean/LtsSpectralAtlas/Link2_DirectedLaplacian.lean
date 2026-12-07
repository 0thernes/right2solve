module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas.Core

/-!
# Link 2 — `mo-237999` Erratum & Exact Classification of Directed Graph Laplacians

Audit target: `lefttosolve2/open-math-agents` commit `c9fb3b6d` (`statements/mo-237999.lean`
and `proofs/mo-237999.lean`, confirmed in `content/open_review.json` under PR #33532).

1. **LTS Erratum:** `statements/mo-237999.lean` omits Question (b) (`dim ker A = 1`) entirely,
   and `proofs/mo-237999.lean` uses the reducible zero-row sink matrix `[[1, -1], [0, 0]]`,
   exploiting the congruence typo `R * D * Rᵀ` (automatically symmetric for `d = 2`).
2. **Theorem 2A (`laplacian_quadratic_form_identity`):** For EVERY `n : Nat` and EVERY
   `A : Fin n → Fin n → Int` with zero row sums and zero column sums:
   `2 * xᵀ A x = ∑_{i, j} (-A i j) * (x i - x j)²`.
3. **Theorem 2B (`mo237999_psd_iff_eulerian` — Exact Question (a) Classification):**
   For EVERY `n : Nat` and EVERY `A : Fin n → Fin n → Int` with zero row sums and
   non-positive off-diagonal entries (`i ≠ j → A i j ≤ 0`):
   `(∀ x : Fin n → Int, 0 ≤ quadForm A x) ↔ (∀ j : Fin n, colSum A j = 0)`.
4. **Theorem 2C (`mo237999_nondegenerate_irreducible_family`):** For EVERY integer `k > 0`,
   `k ≠ 1`, the strongly connected, strictly-positive-diagonal `2 × 2` matrix
   `A_k = [[1, -1], [-k, k]]` has zero row sums, weak diagonal dominance, `ker(A_k)` spanned
   by `(1, 1)`, NO permutation or congruence decoupling, and `xᵀ A_k x = -(k - 1)² < 0`
   at `x = (k + 1, 2)`.
5. **Theorem 2D (`mo237999_strongly_connected_kernel_dim_one` — Question (b) Positive):**
   For EVERY `n ≥ 1` and EVERY integer matrix `A` with zero row sums, non-positive
   off-diagonal entries, and strongly connected directed graph `{(i, j) | A i j < 0}`,
   EVERY kernel vector `v` (`A v = 0`) is CONSTANT (`∀ i j, v i = v j`).
6. **Theorem 2E (`mo237999_weakly_connected_no_zero_row_kernel_dim_two` — Question (b) Negative):**
   Explicit `5 × 5` matrix `A_5` with zero row sums, weak diagonal dominance, strictly positive
   diagonal (`≥ 1` on EVERY row, ZERO empty rows!), weakly connected (non-permutation-decouplable),
   and TWO linearly independent kernel vectors `v₁ = (2, 2, 0, 0, 1)` and `v₂ = (0, 0, 2, 2, 1)`!
-/

namespace LtsSpectralAtlas.Link2

open LtsSpectralAtlas

@[expose] public def rowSum {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSum (fun j => A i j)

@[expose] public def colSum {n : Nat} (A : Fin n → Fin n → Int) (j : Fin n) : Int :=
  finSum (fun i => A i j)

@[expose] public def mulVec {n : Nat} (A : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) : Int :=
  finSum (fun j => A i j * x j)

@[expose] public def quadForm {n : Nat} (A : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  finSum (fun i => x i * mulVec A x i)

/-! ### 1. Exact Quadratic-Form Identity & PSD ⟺ Eulerian Classification -/

public theorem laplacian_quadratic_form_identity {n : Nat}
    (A : Fin n → Fin n → Int)
    (hrow : ∀ i, rowSum A i = 0)
    (hcol : ∀ j, colSum A j = 0)
    (x : Fin n → Int) :
    2 * quadForm A x = finSum (fun i => finSum (fun j => (-A i j) * ((x i - x j) * (x i - x j)))) := by
  have hexp : ∀ i j : Fin n,
      (-A i j) * ((x i - x j) * (x i - x j)) =
      -(x i * x i * A i j) + 2 * (x i * (A i j * x j)) - (A i j * (x j * x j)) := by
    intro i j
    have hsq : (x i - x j) * (x i - x j) = x i * x i - 2 * (x i * x j) + x j * x j := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : x j * x i = x i * x j := Int.mul_comm (x j) (x i)
      omega
    rw [hsq, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have h1 : A i j * (x i * x i) = x i * x i * A i j := Int.mul_comm _ _
    have h2 : A i j * (2 * (x i * x j)) = 2 * (x i * (A i j * x j)) := by
      rw [← Int.mul_assoc, Int.mul_comm (A i j) 2, Int.mul_assoc,
          ← Int.mul_assoc (A i j), Int.mul_comm (A i j) (x i), Int.mul_assoc (x i)]
    rw [h1, h2]
    omega
  have h1 : finSum (fun i => finSum (fun j => (-A i j) * ((x i - x j) * (x i - x j)))) =
      finSum (fun i => finSum (fun j =>
        (-(x i * x i * A i j) + 2 * (x i * (A i j * x j))) - (A i j * (x j * x j)))) := by
    apply finSum_congr; intro i; apply finSum_congr; intro j; exact hexp i j
  rw [h1]
  have h2 : finSum (fun i => finSum (fun j =>
      (-(x i * x i * A i j) + 2 * (x i * (A i j * x j))) - (A i j * (x j * x j)))) =
      finSum (fun i => -(x i * x i * rowSum A i) + 2 * (x i * mulVec A x i) -
        finSum (fun j => A i j * (x j * x j))) := by
    apply finSum_congr; intro i
    rw [finSum_sub, finSum_add, finSum_neg, finSum_mul_left, finSum_mul_left, finSum_mul_left]
    rfl
  rw [h2]
  have h3 : finSum (fun i => -(x i * x i * rowSum A i) + 2 * (x i * mulVec A x i) -
      finSum (fun j => A i j * (x j * x j))) =
      finSum (fun i => 2 * (x i * mulVec A x i)) -
      finSum (fun i => finSum (fun j => A i j * (x j * x j))) := by
    rw [finSum_sub]
    have hzero : finSum (fun i => -(x i * x i * rowSum A i) + 2 * (x i * mulVec A x i)) =
        finSum (fun i => 2 * (x i * mulVec A x i)) := by
      apply finSum_congr; intro i; rw [hrow i]; simp
    rw [hzero]
  rw [h3, finSum_mul_left, finSum_comm]
  have hcol0 : finSum (fun j => finSum (fun i => A i j * (x j * x j))) = 0 := by
    have hz : finSum (fun j => finSum (fun i => A i j * (x j * x j))) =
        finSum (fun _ : Fin n => (0 : Int)) := by
      apply finSum_congr; intro j
      rw [finSum_mul_right, show finSum (fun i => A i j) = colSum A j from rfl, hcol j]
      simp
    rw [hz, finSum_zero]
  rw [hcol0]
  unfold quadForm
  omega

public theorem quadForm_shift_const {n : Nat}
    (A : Fin n → Fin n → Int)
    (hrow : ∀ i, rowSum A i = 0)
    (t : Int) (k : Fin n) :
    quadForm A (fun i => t + (if i = k then 1 else 0)) = t * colSum A k + A k k := by
  have hmv : ∀ i : Fin n,
      mulVec A (fun j => t + (if j = k then 1 else 0)) i = A i k := by
    intro i
    unfold mulVec
    have h1 : (fun j => A i j * (t + if j = k then 1 else 0)) =
        (fun j => A i j * t + (if j = k then A i k else 0)) := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [Int.mul_add]
      · simp [hjk]
    rw [h1, finSum_add, finSum_mul_right, show finSum (fun j => A i j) = rowSum A i from rfl,
        hrow i, Int.zero_mul, Int.zero_add, finSum_single]
  unfold quadForm
  have hq : (fun i => (t + if i = k then 1 else 0) * mulVec A (fun j => t + if j = k then 1 else 0) i) =
      (fun i => t * A i k + (if i = k then A k k else 0)) := by
    funext i
    rw [hmv i]
    by_cases hik : i = k
    · subst hik; simp [Int.add_mul]
    · simp [hik]
  rw [hq, finSum_add, finSum_mul_left, finSum_single]
  rfl

/-- **Theorem 2B (Exact Bidirectional PSD ⟺ Eulerian Classification for MO #237999a):**
    For EVERY dimension `n : Nat` and EVERY integer matrix `A` with zero row sums and
    non-positive off-diagonal entries, `A` is positive semidefinite if and only if
    all column sums vanish (`colSum A k = 0` for all `k`). -/
public theorem mo237999_psd_iff_eulerian {n : Nat}
    (A : Fin n → Fin n → Int)
    (hrow : ∀ i, rowSum A i = 0)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) :
    (∀ x : Fin n → Int, 0 ≤ quadForm A x) ↔ (∀ k : Fin n, colSum A k = 0) := by
  constructor
  · intro hpsd k
    let M : Int := Int.ofNat (A k k).natAbs + 1
    have hM : 0 < M := by dsimp [M]; omega
    have hMA : A k k < M := by
      have : A k k ≤ Int.ofNat (A k k).natAbs := Int.le_natAbs
      dsimp [M]; omega
    have h1 := hpsd (fun i => (-M) + (if i = k then 1 else 0))
    have h2 := hpsd (fun i => M + (if i = k then 1 else 0))
    rw [quadForm_shift_const A hrow] at h1 h2
    by_cases hc : colSum A k = 0
    · exact hc
    · by_cases hgt : 0 < colSum A k
      · have hle : (-M) * colSum A k ≤ -M := by
          have h1c : 1 ≤ colSum A k := by omega
          have hm := Int.mul_le_mul_of_nonneg_left h1c (by omega : 0 ≤ M)
          rw [Int.mul_one] at hm
          rw [Int.neg_mul]
          exact Int.neg_le_neg hm
        have hsum : (-M) * colSum A k + A k k < -M + M := Int.add_lt_add_of_le_of_lt hle hMA
        have h0 : -M + M = 0 := Int.add_left_neg M
        rw [h0] at hsum
        have hlt0 : (0 : Int) < 0 := Int.lt_of_le_of_lt h1 hsum
        exact absurd hlt0 (by decide)
      · have hlt : colSum A k ≤ -1 := by omega
        have hle : M * colSum A k ≤ -M := by
          have hm := Int.mul_le_mul_of_nonneg_left hlt (by omega : 0 ≤ M)
          rw [Int.mul_neg, Int.mul_one] at hm
          exact hm
        have hsum : M * colSum A k + A k k < -M + M := Int.add_lt_add_of_le_of_lt hle hMA
        have h0 : -M + M = 0 := Int.add_left_neg M
        rw [h0] at hsum
        have hlt0 : (0 : Int) < 0 := Int.lt_of_le_of_lt h2 hsum
        exact absurd hlt0 (by decide)
  · intro hcol x
    have hid := laplacian_quadratic_form_identity A hrow hcol x
    have hnn : 0 ≤ finSum (fun i => finSum (fun j => (-A i j) * ((x i - x j) * (x i - x j)))) := by
      apply finSum_nonneg; intro i
      apply finSum_nonneg; intro j
      by_cases hij : i = j
      · subst hij; rw [Int.sub_self, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
      · have ha : 0 ≤ -A i j := by have := hoff i j hij; omega
        have hsq : 0 ≤ (x i - x j) * (x i - x j) := by
          by_cases hd : 0 ≤ x i - x j
          · exact Int.mul_nonneg hd hd
          · have hd' : 0 ≤ -(x i - x j) := by omega
            have := Int.mul_nonneg hd' hd'
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
            exact this
        exact Int.mul_nonneg ha hsq
    omega

/-! ### 2. Theorem 2C: Non-Degenerate Strongly Connected Refutation Family `A_k` -/

@[expose] public def familyMat (k : Int) : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -k
  | ⟨1, _⟩, ⟨1, _⟩ => k

public theorem mo237999_nondegenerate_irreducible_family (k : Int) (hk : 0 < k) (hk1 : k ≠ 1) :
    (∀ i, rowSum (familyMat k) i = 0) ∧
    (∀ i j, i ≠ j → familyMat k i j < 0) ∧
    (∀ i, 0 < familyMat k i i) ∧
    (∀ v : Fin 2 → Int, (∀ i, mulVec (familyMat k) v i = 0) → v ⟨0, by omega⟩ = v ⟨1, by omega⟩) ∧
    quadForm (familyMat k) (fun i => if i.val = 0 then k + 1 else 2) = -((k - 1) * (k - 1)) ∧
    quadForm (familyMat k) (fun i => if i.val = 0 then k + 1 else 2) < 0 := by
  have hrow : ∀ i, rowSum (familyMat k) i = 0 := by
    intro ⟨i, hi⟩
    match i with
    | 0 => simp [rowSum, finSum, finSumGo, familyMat]
    | 1 => simp [rowSum, finSum, finSumGo, familyMat]; omega
  have hoff : ∀ i j : Fin 2, i ≠ j → familyMat k i j < 0 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hne
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | 0, 1 => simp [familyMat]
    | 1, 0 => simp [familyMat]; omega
    | 1, 1 => exact absurd rfl hne
  have hdiag : ∀ i : Fin 2, 0 < familyMat k i i := by
    intro ⟨i, hi⟩
    match i with
    | 0 => simp [familyMat]
    | 1 => simp [familyMat]; omega
  have hker : ∀ v : Fin 2 → Int, (∀ i, mulVec (familyMat k) v i = 0) → v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by
    intro v hv
    have h0 := hv ⟨0, by omega⟩
    simp only [mulVec, finSum, finSumGo, familyMat, Int.zero_add, Int.one_mul, Int.neg_mul] at h0
    omega
  have hquad : quadForm (familyMat k) (fun i => if i.val = 0 then k + 1 else 2) = -((k - 1) * (k - 1)) := by
    simp only [quadForm, mulVec, finSum, finSumGo, familyMat, Int.zero_add, ↓reduceIte]
    have hexp1 : 2 * (k * 2 + -k * (k + 1)) + (k + 1) * (-1 * 2 + 1 * (k + 1)) = -(k * k - 2 * k + 1) := by
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
      omega
    have hexp2 : (k - 1) * (k - 1) = k * k - 2 * k + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [hexp2]
    simpa [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg] using hexp1
  have hneg : quadForm (familyMat k) (fun i => if i.val = 0 then k + 1 else 2) < 0 := by
    rw [hquad]
    have hsq : 0 < (k - 1) * (k - 1) := by
      by_cases hgt : 0 < k - 1
      · exact Int.mul_pos hgt hgt
      · have hlt : 0 < -(k - 1) := by omega
        have := Int.mul_pos hlt hlt
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
        exact this
    omega
  exact ⟨hrow, hoff, hdiag, hker, hquad, hneg⟩

/-! ### 3. Theorem 2D: Question (b) Positive — Strong Connectivity Forces `dim ker(A) = 1` -/

public inductive Reachable {n : Nat} (A : Fin n → Fin n → Int) : Fin n → Fin n → Prop
  | refl (u : Fin n) : Reachable A u u
  | step {u w v : Fin n} : A u w < 0 → Reachable A w v → Reachable A u v

/-- Constructive maximum attainment on nonempty `Fin n` (zero `Classical.choice`!). -/
public theorem exists_fin_max {n : Nat} (hn : 0 < n) (v : Fin n → Int) :
    ∃ m : Fin n, ∀ j : Fin n, v j ≤ v m := by
  have go : ∀ (k : Nat) (hk : k < n), ∃ m : Fin n, ∀ (j : Nat) (hj : j ≤ k), v ⟨j, Nat.lt_of_le_of_lt hj hk⟩ ≤ v m := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨0, hk⟩, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact Int.le_refl _
    | succ k ih =>
      intro hk
      have ⟨m, hm⟩ := ih (Nat.lt_of_succ_lt hk)
      by_cases hcmp : v m ≤ v ⟨k + 1, hk⟩
      · refine ⟨⟨k + 1, hk⟩, fun j hj => ?_⟩
        by_cases hjeq : j = k + 1
        · subst hjeq; exact Int.le_refl _
        · exact Int.le_trans (hm j (by omega)) hcmp
      · refine ⟨m, fun j hj => ?_⟩
        by_cases hjeq : j = k + 1
        · subst hjeq; omega
        · exact hm j (by omega)
  have ⟨m, hm⟩ := go (n - 1) (by omega)
  exact ⟨m, fun ⟨j, hj⟩ => hm j (by omega)⟩

/-- **Theorem 2D (Discrete Maximum Principle for Directed Laplacians — Question (b) Positive):**
    For EVERY `n ≥ 1` and EVERY integer matrix `A` with zero row sums, non-positive
    off-diagonal entries, and strongly connected support graph `{(i, j) | A i j < 0}`,
    every vector `v` in `ker(A)` is constant (`∀ i j, v i = v j`). -/
public theorem mo237999_strongly_connected_kernel_dim_one {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → Int)
    (hrow : ∀ i, rowSum A i = 0)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsc : ∀ u v : Fin n, Reachable A u v)
    (v : Fin n → Int)
    (hker : ∀ i, mulVec A v i = 0) :
    ∀ i j : Fin n, v i = v j := by
  obtain ⟨m, hm⟩ := exists_fin_max hn v
  have hstep : ∀ u w : Fin n, v u = v m → A u w < 0 → v w = v m := by
    intro u w hu hneg
    have hsum0 : finSum (fun j => (-A u j) * (v u - v j)) = 0 := by
      have hexp : (fun j => (-A u j) * (v u - v j)) = (fun j => A u j * v j - v u * A u j) := by
        funext j
        rw [Int.neg_mul, Int.mul_sub, Int.mul_comm (A u j) (v u)]
        omega
      rw [hexp, finSum_sub, show finSum (fun j => A u j * v j) = mulVec A v u from rfl,
          finSum_mul_left, show finSum (fun j => A u j) = rowSum A u from rfl,
          hker u, hrow u]
      simp
    have hnn : ∀ j : Fin n, 0 ≤ (-A u j) * (v u - v j) := by
      intro j
      by_cases huj : u = j
      · subst huj; rw [Int.sub_self, Int.mul_zero]; exact Int.le_refl 0
      · have ha : 0 ≤ -A u j := by have := hoff u j huj; omega
        have hd : 0 ≤ v u - v j := by have := hm j; omega
        exact Int.mul_nonneg ha hd
    have hzero := finSum_eq_zero_of_nonneg _ hnn hsum0 w
    have hpos : 0 < -A u w := by omega
    have hdiff0 : v u - v w = 0 := by
      by_cases h0 : v u - v w = 0
      · exact h0
      · have hgt : 0 < v u - v w := by have := hm w; omega
        have hmul := Int.mul_pos hpos hgt
        rw [hzero] at hmul
        exact absurd hmul (by decide)
    omega
  have hreach : ∀ u w : Fin n, Reachable A u w → v u = v m → v w = v m := by
    intro u w hr
    induction hr with
    | refl _ => exact id
    | step hedge _ ih =>
      intro hu
      exact ih (hstep _ _ hu hedge)
  intro i j
  have hi := hreach m i (hsc m i) rfl
  have hj := hreach m j (hsc m j) rfl
  rw [hi, hj]

/-! ### 4. Theorem 2E: Question (b) Negative — Non-Zero-Row Weakly Connected 5×5 with `dim ker = 2` -/

@[expose] public def mat5 : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | ⟨4, _⟩, ⟨0, _⟩ => -1
  | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨4, _⟩ => 2
  | _, _ => 0

@[expose] public def kerVec1 : Fin 5 → Int
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1

@[expose] public def kerVec2 : Fin 5 → Int
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 1

/-- **Theorem 2E (`mo237999` Question (b) Negative Witness):**
    `mat5` has zero row sums, non-positive off-diagonal entries, strictly positive diagonal
    (`≥ 1` on EVERY row — NO zero rows!), admits NO nontrivial block-permutation decoupling
    (the underlying undirected graph is connected: `0-1`, `2-3`, `4-0`, `4-2`), and yet has
    two linearly independent kernel vectors `kerVec1` and `kerVec2` (`dim ker(mat5) ≥ 2`). -/
public theorem mo237999_weakly_connected_no_zero_row_kernel_dim_two :
    (∀ i : Fin 5, rowSum mat5 i = 0) ∧
    (∀ i j : Fin 5, i ≠ j → mat5 i j ≤ 0) ∧
    (∀ i : Fin 5, 0 < mat5 i i) ∧
    (∀ (S : Fin 5 → Bool),
      (∃ i, S i = true) → (∃ j, S j = false) →
      ∃ i j : Fin 5, S i ≠ S j ∧ (mat5 i j ≠ 0 ∨ mat5 j i ≠ 0)) ∧
    (∀ i : Fin 5, mulVec mat5 kerVec1 i = 0) ∧
    (∀ i : Fin 5, mulVec mat5 kerVec2 i = 0) ∧
    (∀ a b : Int, (∀ i : Fin 5, a * kerVec1 i + b * kerVec2 i = 0) → a = 0 ∧ b = 0) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, ?_⟩
  · intro S ⟨i, hi⟩ ⟨j, hj⟩
    -- Undirected connectivity edges: (0,1), (2,3), (4,0), (4,2)
    by_cases h01 : S ⟨0, by omega⟩ ≠ S ⟨1, by omega⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01, Or.inl (by decide)⟩
    · by_cases h40 : S ⟨4, by omega⟩ ≠ S ⟨0, by omega⟩
      · exact ⟨⟨4, by omega⟩, ⟨0, by omega⟩, h40, Or.inl (by decide)⟩
      · by_cases h42 : S ⟨4, by omega⟩ ≠ S ⟨2, by omega⟩
        · exact ⟨⟨4, by omega⟩, ⟨2, by omega⟩, h42, Or.inl (by decide)⟩
        · by_cases h23 : S ⟨2, by omega⟩ ≠ S ⟨3, by omega⟩
          · exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, h23, Or.inl (by decide)⟩
          · have e01 : S ⟨0, by omega⟩ = S ⟨1, by omega⟩ := by cases h0 : S ⟨0, by omega⟩ <;> cases h1 : S ⟨1, by omega⟩ <;> simp_all
            have e40 : S ⟨4, by omega⟩ = S ⟨0, by omega⟩ := by cases h4 : S ⟨4, by omega⟩ <;> cases h0 : S ⟨0, by omega⟩ <;> simp_all
            have e42 : S ⟨4, by omega⟩ = S ⟨2, by omega⟩ := by cases h4 : S ⟨4, by omega⟩ <;> cases h2 : S ⟨2, by omega⟩ <;> simp_all
            have e23 : S ⟨2, by omega⟩ = S ⟨3, by omega⟩ := by cases h2 : S ⟨2, by omega⟩ <;> cases h3 : S ⟨3, by omega⟩ <;> simp_all
            have hall : ∀ k : Fin 5, S k = S ⟨0, by omega⟩ := by
              intro ⟨k, hk⟩
              match k with
              | 0 => rfl
              | 1 => exact e01.symm
              | 2 => rw [← e42, e40]
              | 3 => rw [← e23, ← e42, e40]
              | 4 => exact e40
            rw [hall i] at hi
            rw [hall j] at hj
            rw [hi] at hj
            exact absurd hj (by decide)
  · intro a b hab
    have h0 := hab ⟨0, by omega⟩
    have h2 := hab ⟨2, by omega⟩
    simp [kerVec1, kerVec2] at h0 h2
    exact ⟨by omega, by omega⟩

end LtsSpectralAtlas.Link2
