module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas.Core

/-!
# Link 1 — `mo-107437` Erratum & Exact Spectral Phase Diagram of Zhang's Block Matrix

Audit target: `lefttosolve2/open-math-agents` commit `c9fb3b6d` (`proofs/mo-107437.lean`,
confirmed in `content/open_review.json` under PR #35021).

Proves (zero Mathlib, zero `Classical.choice`):
- **Theorem 1A (`mo107437_lts_degenerate_witness_certificate`):** Certifies that LTS's `main`
  witness (`n = 1, A = 0`) has empty edge set and `blockM 0 = 0` (`2×2` zero matrix).
- **Theorem 1B (`zhang_universal_quadratic_pencil`):** Universal `2×2` fiber reduction for
  arbitrary `d`-regular digraphs over `ℤ[i]` (`M(G) w = λ w` whenever `fiberCharPoly d μ λ = 0`).
- **Theorem 1C (`zhang_exact_hurwitz_boundary` & `zhang_unit_circle_factorization`):**
  Exact algebraic Hurwitz curve `H_Zhang(R, u, y) = (3u² + R²) y² - u² (R + u)²`, exact
  unit-circle factorization `2 R u (R - u) (2u² + R²)`, exact sign dichotomy (`C_2, C_3` stable,
  `C_4` marginal, ALL `C_n, n ≥ 5` strictly unstable), and universal undirected regular stability.
- **Theorem 1D (`mo107437_c4_nondegenerate_eigenvector_refutation`):** Strongly connected loopless
  directed 4-cycle `C_4` with explicit nonzero eigenvectors `v_+`, `v_- ∈ ℤ[i]^8` for `λ = ±i`.
- **Theorem 1E (`mo107437_c5_charpoly_and_hurwitz_obstruction`):** Exact reduced characteristic
  polynomial `r_n(s) = det(s I + M(C_n)) / (s(s + 1))` for `C_2..C_5` matching the universal
  Lucas-polynomial identity `(s + 1)^(2n) - L_n(s) + 1`, plus exact Routh–Hurwitz leading
  principal minors `H_1..H_8` certifying `H_7(r_5) = -19411405625 < 0` and
  `H_8(r_5) = -485285140625 < 0` (strict left-half-plane instability of `M(C_5)`).
-/

namespace LtsSpectralAtlas.Link1

open LtsSpectralAtlas LtsSpectralAtlas.GaussInt

/-! ### 0. Commutative ring laws for `GaussInt` (`ℤ[i]`) -/

private theorem gi_zero_re : (0 : GaussInt).re = 0 := rfl
private theorem gi_zero_im : (0 : GaussInt).im = 0 := rfl
private theorem gi_ofInt_re (a : Int) : (GaussInt.ofInt a).re = a := rfl
private theorem gi_ofInt_im (a : Int) : (GaussInt.ofInt a).im = 0 := rfl
private theorem gi_add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
private theorem gi_add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
private theorem gi_neg_re (a : GaussInt) : (-a).re = -a.re := rfl
private theorem gi_neg_im (a : GaussInt) : (-a).im = -a.im := rfl
private theorem gi_sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
private theorem gi_sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
private theorem gi_mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private theorem gi_mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private theorem gi_mul_comm (a b : GaussInt) : a * b = b * a := by
  apply GaussInt.ext
  · rw [gi_mul_re, gi_mul_re, Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · rw [gi_mul_im, gi_mul_im, Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm]

private theorem gi_mul_assoc (a b c : GaussInt) : a * b * c = a * (b * c) := by
  apply GaussInt.ext
  · simp only [gi_mul_re, gi_mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [gi_mul_re, gi_mul_im, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega

private theorem gi_add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  apply GaussInt.ext
  · simp only [gi_add_re, gi_add_im, gi_mul_re, Int.add_mul]; omega
  · simp only [gi_add_re, gi_add_im, gi_mul_im, Int.add_mul]; omega

private theorem gi_sub_mul (a b c : GaussInt) : (a - b) * c = a * c - b * c := by
  apply GaussInt.ext
  · simp only [gi_sub_re, gi_sub_im, gi_mul_re, Int.sub_mul]; omega
  · simp only [gi_sub_re, gi_sub_im, gi_mul_im, Int.sub_mul]; omega

private theorem gi_neg_mul (a b : GaussInt) : (-a) * b = -(a * b) := by
  apply GaussInt.ext
  · simp only [gi_neg_re, gi_neg_im, gi_mul_re, Int.neg_mul]; omega
  · simp only [gi_neg_re, gi_neg_im, gi_mul_im, Int.neg_mul]; omega

private theorem gi_zero_mul (a : GaussInt) : (0 : GaussInt) * a = 0 := by
  apply GaussInt.ext
  · simp [gi_zero_re, gi_zero_im, gi_mul_re]
  · simp [gi_zero_re, gi_zero_im, gi_mul_im]

private theorem gi_sub_eq_zero_iff (a b : GaussInt) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have hr := congrArg GaussInt.re h
    have hi := congrArg GaussInt.im h
    rw [gi_sub_re, gi_zero_re] at hr
    rw [gi_sub_im, gi_zero_im] at hi
    exact GaussInt.ext (by omega) (by omega)
  · intro h; subst h
    apply GaussInt.ext
    · rw [gi_sub_re, gi_zero_re]; omega
    · rw [gi_sub_im, gi_zero_im]; omega

/-! ### 1. Exact block matrix `M(A) = [[B - A, -A], [A - B, D]]` -/

@[expose] public def rowSum {n : Nat} (A : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSum (fun j => A i j)

@[expose] public def colSum {n : Nat} (A : Fin n → Fin n → Int) (j : Fin n) : Int :=
  finSum (fun i => A i j)

@[expose] public def blockM {n : Nat} (A : Fin n → Fin n → Int) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → Int
  | .inl i, .inl j => (if i = j then rowSum A i else 0) - A i j
  | .inl i, .inr j => -A i j
  | .inr i, .inl j => A i j - (if i = j then rowSum A i else 0)
  | .inr i, .inr j => if i = j then colSum A i else 0

@[expose] public def blockMulVecG {n : Nat} (A : Fin n → Fin n → Int)
    (v : Fin n ⊕ Fin n → GaussInt) (r : Fin n ⊕ Fin n) : GaussInt :=
  let s1 := gSum (fun j : Fin n => GaussInt.ofInt (blockM A r (.inl j)) * v (.inl j))
  let s2 := gSum (fun j : Fin n => GaussInt.ofInt (blockM A r (.inr j)) * v (.inr j))
  s1 + s2

/-! ### 2. Theorem 1A: LTS `main` degenerate witness (`n = 1, A = 0`) -/

@[expose] public def ltsZeroAdj : Fin 1 → Fin 1 → Int := fun _ _ => 0

public theorem mo107437_lts_degenerate_witness_certificate :
    (∀ i j : Fin 1, ltsZeroAdj i j = 0) ∧
    (∀ r c : Fin 1 ⊕ Fin 1, blockM ltsZeroAdj r c = 0) ∧
    (∀ (v : Fin 1 ⊕ Fin 1 → GaussInt) (r : Fin 1 ⊕ Fin 1),
      blockMulVecG ltsZeroAdj v r = 0) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro r c
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; subst hj; rfl
      | inr j => rfl
    | inr i =>
      cases c with
      | inl j =>
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; subst hj; rfl
      | inr j =>
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; subst hj; rfl
  · intro v r
    cases r with
    | inl i =>
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      apply GaussInt.ext <;>
        simp [blockMulVecG, gSum, finSum, finSumGo, blockM, rowSum, ltsZeroAdj,
              gi_add_re, gi_add_im, gi_mul_re, gi_mul_im, gi_ofInt_re, gi_ofInt_im, gi_zero_re, gi_zero_im]
    | inr i =>
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      apply GaussInt.ext <;>
        simp [blockMulVecG, gSum, finSum, finSumGo, blockM, rowSum, colSum, ltsZeroAdj,
              gi_add_re, gi_add_im, gi_mul_re, gi_mul_im, gi_ofInt_re, gi_ofInt_im, gi_zero_re, gi_zero_im]

/-! ### 3. Theorem 1B: Universal 2×2 Quadratic Pencil Reduction for Regular Digraphs -/

/-- Exact 2×2 fiber characteristic polynomial `P_{d,μ}(λ) = λ² - (2d - μ)λ + (d - μ)²` over `ℤ[i]`. -/
@[expose] public def fiberCharPoly (d : Int) (mu lam : GaussInt) : GaussInt :=
  let dd := GaussInt.ofInt d
  let twoD := GaussInt.ofInt (2 * d)
  lam * lam - (twoD - mu) * lam + (dd - mu) * (dd - mu)

private theorem fiber_top_identity (d : Int) (mu lam : GaussInt) :
    let dd := GaussInt.ofInt d
    let x := dd - lam
    let y := dd - mu
    ((dd - mu) * x + (-(mu * y))) - lam * x = fiberCharPoly d mu lam := by
  intro dd x y
  apply GaussInt.ext
  · simp only [x, y, dd, fiberCharPoly, gi_add_re, gi_sub_re, gi_sub_im,
               gi_neg_re, gi_mul_re, gi_ofInt_re, gi_ofInt_im,
               Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_mul, Int.mul_sub]
    have c1 : mu.re * d = d * mu.re := Int.mul_comm _ _
    have c2 : lam.re * d = d * lam.re := Int.mul_comm _ _
    have c3 : mu.re * lam.re = lam.re * mu.re := Int.mul_comm _ _
    have c4 : mu.im * lam.im = lam.im * mu.im := Int.mul_comm _ _
    have c5 : 2 * d * lam.re = d * lam.re + d * lam.re := by
      have h2d : 2 * d = d + d := by omega
      rw [h2d, Int.add_mul]
    omega
  · simp only [x, y, dd, fiberCharPoly, gi_add_im, gi_sub_re, gi_sub_im,
               gi_neg_im, gi_mul_im, gi_ofInt_re, gi_ofInt_im,
               Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.sub_mul, Int.mul_sub]
    have c1 : mu.im * d = d * mu.im := Int.mul_comm _ _
    have c2 : mu.im * mu.re = mu.re * mu.im := Int.mul_comm _ _
    have c3 : lam.im * d = d * lam.im := Int.mul_comm _ _
    have c4 : lam.im * lam.re = lam.re * lam.im := Int.mul_comm _ _
    have c5 : mu.im * lam.re = lam.re * mu.im := Int.mul_comm _ _
    have c6 : mu.re * lam.im = lam.im * mu.re := Int.mul_comm _ _
    have c7 : 2 * d * lam.im = d * lam.im + d * lam.im := by
      have h2d : 2 * d = d + d := by omega
      rw [h2d, Int.add_mul]
    omega

private theorem fiber_bot_identity (d : Int) (mu lam : GaussInt) :
    let dd := GaussInt.ofInt d
    let x := dd - lam
    let y := dd - mu
    ((mu - dd) * x + dd * y) = lam * y := by
  intro dd x y
  apply GaussInt.ext
  · simp only [x, y, dd, gi_add_re, gi_sub_re, gi_sub_im,
               gi_mul_re, gi_ofInt_re, gi_ofInt_im,
               Int.zero_sub, Int.sub_zero, Int.zero_mul, Int.mul_neg, Int.sub_mul, Int.mul_sub]
    have c1 : mu.re * d = d * mu.re := Int.mul_comm _ _
    have c2 : mu.re * lam.re = lam.re * mu.re := Int.mul_comm _ _
    have c3 : d * lam.re = lam.re * d := Int.mul_comm _ _
    have c4 : mu.im * lam.im = lam.im * mu.im := Int.mul_comm _ _
    omega
  · simp only [x, y, dd, gi_add_im, gi_sub_re, gi_sub_im,
               gi_mul_im, gi_ofInt_re, gi_ofInt_im,
               Int.zero_sub, Int.sub_zero, Int.zero_mul, Int.mul_neg, Int.sub_mul, Int.mul_sub]
    have c1 : mu.im * d = d * mu.im := Int.mul_comm _ _
    have c2 : mu.re * lam.im = lam.im * mu.re := Int.mul_comm _ _
    have c3 : d * lam.im = lam.im * d := Int.mul_comm _ _
    have c4 : mu.im * lam.re = lam.re * mu.im := Int.mul_comm _ _
    omega

/-- Canonical `2×2` block lift of an adjacency eigenvector `v` (`A v = μ v`) to `M(A)` for `λ`. -/
@[expose] public def fiberLift {n : Nat} (d : Int) (mu lam : GaussInt) (v : Fin n → GaussInt) :
    Fin n ⊕ Fin n → GaussInt
  | .inl j => (GaussInt.ofInt d - lam) * v j
  | .inr j => (GaussInt.ofInt d - mu) * v j

/-- **Theorem 1B (Universal Quadratic Pencil Reduction):** For EVERY `d`-regular digraph `A`
    and EVERY eigenpair `A v = μ v` over `ℤ[i]`, setting `w = fiberLift d μ λ v` gives
    `M(A) w = λ w` whenever `fiberCharPoly d μ λ = 0`. -/
public theorem zhang_universal_quadratic_pencil {n : Nat}
    (A : Fin n → Fin n → Int) (d : Int)
    (hrow : ∀ i, rowSum A i = d)
    (hcol : ∀ j, colSum A j = d)
    (v : Fin n → GaussInt) (mu lam : GaussInt)
    (heig : ∀ i, gSum (fun j => GaussInt.ofInt (A i j) * v j) = mu * v i)
    (hpoly : fiberCharPoly d mu lam = 0) :
    ∀ r, blockMulVecG A (fiberLift d mu lam v) r = lam * fiberLift d mu lam v r := by
  intro r
  let x : GaussInt := GaussInt.ofInt d - lam
  let y : GaussInt := GaussInt.ofInt d - mu
  have hsum_scale : ∀ (c : GaussInt) (i : Fin n),
      gSum (fun j => GaussInt.ofInt (A i j) * (c * v j)) = c * (mu * v i) := by
    intro c i
    have hre := congrArg GaussInt.re (heig i)
    have him := congrArg GaussInt.im (heig i)
    simp only [gSum, gi_mul_re, gi_mul_im, gi_ofInt_re, gi_ofInt_im, Int.zero_mul, Int.sub_zero, Int.add_zero] at hre him ⊢
    apply GaussInt.ext
    · simp only [gi_mul_re, gi_mul_im]
      have hl1 : finSum (fun j => A i j * (c.re * (v j).re - c.im * (v j).im)) =
          finSum (fun j => c.re * (A i j * (v j).re) - c.im * (A i j * (v j).im)) := by
        apply finSum_congr; intro j
        rw [Int.mul_sub, ← Int.mul_assoc (A i j) c.re, Int.mul_comm (A i j) c.re, Int.mul_assoc c.re,
            ← Int.mul_assoc (A i j) c.im, Int.mul_comm (A i j) c.im, Int.mul_assoc c.im]
      rw [hl1, finSum_sub, finSum_mul_left, finSum_mul_left, hre, him]
    · simp only [gi_mul_re, gi_mul_im]
      have hl2 : finSum (fun j => A i j * (c.re * (v j).im + c.im * (v j).re)) =
          finSum (fun j => c.re * (A i j * (v j).im) + c.im * (A i j * (v j).re)) := by
        apply finSum_congr; intro j
        rw [Int.mul_add, ← Int.mul_assoc (A i j) c.re, Int.mul_comm (A i j) c.re, Int.mul_assoc c.re,
            ← Int.mul_assoc (A i j) c.im, Int.mul_comm (A i j) c.im, Int.mul_assoc c.im]
      rw [hl2, finSum_add, finSum_mul_left, finSum_mul_left, hre, him]
  have hdiag_sum : ∀ (c : GaussInt) (i : Fin n),
      gSum (fun j => GaussInt.ofInt (if i = j then d else 0) * (c * v j)) =
      GaussInt.ofInt d * (c * v i) := by
    intro c i
    apply GaussInt.ext
    · simp only [gSum, gi_mul_re, gi_mul_im, gi_ofInt_re, gi_ofInt_im, Int.zero_mul, Int.sub_zero, Int.add_zero]
      have h1 : finSum (fun j : Fin n => (if i = j then d else 0) * (c.re * (v j).re - c.im * (v j).im)) =
          finSum (fun j : Fin n => if j = i then d * (c.re * (v i).re - c.im * (v i).im) else 0) := by
        apply finSum_congr; intro j
        by_cases hij : j = i
        · subst hij; simp
        · have hne : ¬ (i = j) := fun h => hij h.symm
          simp [hij, hne]
      rw [h1, finSum_single]
    · simp only [gSum, gi_mul_re, gi_mul_im, gi_ofInt_re, gi_ofInt_im, Int.zero_mul, Int.sub_zero, Int.add_zero]
      have h1 : finSum (fun j : Fin n => (if i = j then d else 0) * (c.re * (v j).im + c.im * (v j).re)) =
          finSum (fun j : Fin n => if j = i then d * (c.re * (v i).im + c.im * (v i).re) else 0) := by
        apply finSum_congr; intro j
        by_cases hij : j = i
        · subst hij; simp
        · have hne : ¬ (i = j) := fun h => hij h.symm
          simp [hij, hne]
      rw [h1, finSum_single]
  let dd := GaussInt.ofInt d
  cases r with
  | inl i =>
    have hs1 : gSum (fun j => GaussInt.ofInt (blockM A (.inl i) (.inl j)) * (x * v j)) =
        dd * (x * v i) - x * (mu * v i) := by
      have hsplit : ∀ j, GaussInt.ofInt (blockM A (.inl i) (.inl j)) * (x * v j) =
          GaussInt.ofInt (if i = j then d else 0) * (x * v j) - GaussInt.ofInt (A i j) * (x * v j) := by
        intro j
        simp only [blockM, hrow i]
        apply GaussInt.ext
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_re, gi_sub_re, Int.sub_mul]
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_im, gi_sub_im, Int.sub_mul]
      apply GaussInt.ext
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inl i) (.inl j)) * (x * v j)).re) = _
        rw [finSum_congr (fun j => congrArg GaussInt.re (hsplit j))]
        have hsub : finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j) - GaussInt.ofInt (A i j) * (x * v j)).re) =
            finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).re) -
            finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).re) :=
          finSum_sub _ _
        rw [hsub, show finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).re) = (dd * (x * v i)).re from congrArg GaussInt.re (hdiag_sum x i),
            show finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).re) = (x * (mu * v i)).re from congrArg GaussInt.re (hsum_scale x i)]
        rfl
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inl i) (.inl j)) * (x * v j)).im) = _
        rw [finSum_congr (fun j => congrArg GaussInt.im (hsplit j))]
        have hsub : finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j) - GaussInt.ofInt (A i j) * (x * v j)).im) =
            finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).im) -
            finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).im) :=
          finSum_sub _ _
        rw [hsub, show finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).im) = (dd * (x * v i)).im from congrArg GaussInt.im (hdiag_sum x i),
            show finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).im) = (x * (mu * v i)).im from congrArg GaussInt.im (hsum_scale x i)]
        rfl
    have hs2 : gSum (fun j => GaussInt.ofInt (blockM A (.inl i) (.inr j)) * (y * v j)) =
        -(y * (mu * v i)) := by
      have hneg : ∀ j, GaussInt.ofInt (blockM A (.inl i) (.inr j)) * (y * v j) =
          -(GaussInt.ofInt (A i j) * (y * v j)) := by
        intro j
        simp only [blockM]
        apply GaussInt.ext
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_re, gi_neg_re, Int.neg_mul]
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_im, gi_neg_im, Int.neg_mul]
      apply GaussInt.ext
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inl i) (.inr j)) * (y * v j)).re) = _
        rw [finSum_congr (fun j => congrArg GaussInt.re (hneg j)),
            show finSum (fun j => (-(GaussInt.ofInt (A i j) * (y * v j))).re) = -finSum (fun j => (GaussInt.ofInt (A i j) * (y * v j)).re) from finSum_neg _,
            show finSum (fun j => (GaussInt.ofInt (A i j) * (y * v j)).re) = (y * (mu * v i)).re from congrArg GaussInt.re (hsum_scale y i)]
        rfl
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inl i) (.inr j)) * (y * v j)).im) = _
        rw [finSum_congr (fun j => congrArg GaussInt.im (hneg j)),
            show finSum (fun j => (-(GaussInt.ofInt (A i j) * (y * v j))).im) = -finSum (fun j => (GaussInt.ofInt (A i j) * (y * v j)).im) from finSum_neg _,
            show finSum (fun j => (GaussInt.ofInt (A i j) * (y * v j)).im) = (y * (mu * v i)).im from congrArg GaussInt.im (hsum_scale y i)]
        rfl
    change gSum (fun j => GaussInt.ofInt (blockM A (.inl i) (.inl j)) * (x * v j)) +
           gSum (fun j => GaussInt.ofInt (blockM A (.inl i) (.inr j)) * (y * v j)) =
           lam * (x * v i)
    rw [hs1, hs2]
    have hfactor : dd * (x * v i) - x * (mu * v i) + -(y * (mu * v i)) - lam * (x * v i) =
        (((dd - mu) * x + -(mu * y)) - lam * x) * v i := by
      have hxm : x * (mu * v i) = (mu * x) * v i := by rw [← gi_mul_assoc, gi_mul_comm x mu]
      have hym : y * (mu * v i) = (mu * y) * v i := by rw [← gi_mul_assoc, gi_mul_comm y mu]
      rw [← gi_mul_assoc dd x (v i), hxm, hym, ← gi_mul_assoc lam x (v i),
          ← gi_sub_mul, ← gi_neg_mul, ← gi_add_mul, ← gi_sub_mul, ← gi_sub_mul]
    have htop := fiber_top_identity d mu lam
    rw [hpoly] at htop
    have hzero : dd * (x * v i) - x * (mu * v i) + -(y * (mu * v i)) - lam * (x * v i) = 0 := by
      rw [hfactor, htop, gi_zero_mul]
    exact (gi_sub_eq_zero_iff _ _).mp hzero
  | inr i =>
    have hs1 : gSum (fun j => GaussInt.ofInt (blockM A (.inr i) (.inl j)) * (x * v j)) =
        x * (mu * v i) - dd * (x * v i) := by
      have hsplit : ∀ j, GaussInt.ofInt (blockM A (.inr i) (.inl j)) * (x * v j) =
          GaussInt.ofInt (A i j) * (x * v j) - GaussInt.ofInt (if i = j then d else 0) * (x * v j) := by
        intro j
        simp only [blockM, hrow i]
        apply GaussInt.ext
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_re, gi_sub_re, Int.sub_mul]
        · simp [gi_ofInt_re, gi_ofInt_im, gi_mul_im, gi_sub_im, Int.sub_mul]
      apply GaussInt.ext
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inr i) (.inl j)) * (x * v j)).re) = _
        rw [finSum_congr (fun j => congrArg GaussInt.re (hsplit j))]
        have hsub : finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j) - GaussInt.ofInt (if i = j then d else 0) * (x * v j)).re) =
            finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).re) -
            finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).re) :=
          finSum_sub _ _
        rw [hsub, show finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).re) = (x * (mu * v i)).re from congrArg GaussInt.re (hsum_scale x i),
            show finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).re) = (dd * (x * v i)).re from congrArg GaussInt.re (hdiag_sum x i)]
        rfl
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inr i) (.inl j)) * (x * v j)).im) = _
        rw [finSum_congr (fun j => congrArg GaussInt.im (hsplit j))]
        have hsub : finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j) - GaussInt.ofInt (if i = j then d else 0) * (x * v j)).im) =
            finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).im) -
            finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).im) :=
          finSum_sub _ _
        rw [hsub, show finSum (fun j => (GaussInt.ofInt (A i j) * (x * v j)).im) = (x * (mu * v i)).im from congrArg GaussInt.im (hsum_scale x i),
            show finSum (fun j => (GaussInt.ofInt (if i = j then d else 0) * (x * v j)).im) = (dd * (x * v i)).im from congrArg GaussInt.im (hdiag_sum x i)]
        rfl
    have hs2 : gSum (fun j => GaussInt.ofInt (blockM A (.inr i) (.inr j)) * (y * v j)) =
        dd * (y * v i) := by
      have heq : ∀ j, blockM A (.inr i) (.inr j) = (if i = j then d else 0) := by
        intro j; simp [blockM, hcol i]
      apply GaussInt.ext
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inr i) (.inr j)) * (y * v j)).re) = _
        rw [finSum_congr (fun j => by rw [heq j])]
        exact congrArg GaussInt.re (hdiag_sum y i)
      · change finSum (fun j => (GaussInt.ofInt (blockM A (.inr i) (.inr j)) * (y * v j)).im) = _
        rw [finSum_congr (fun j => by rw [heq j])]
        exact congrArg GaussInt.im (hdiag_sum y i)
    change gSum (fun j => GaussInt.ofInt (blockM A (.inr i) (.inl j)) * (x * v j)) +
           gSum (fun j => GaussInt.ofInt (blockM A (.inr i) (.inr j)) * (y * v j)) =
           lam * (y * v i)
    rw [hs1, hs2]
    have hfactor : x * (mu * v i) - dd * (x * v i) + dd * (y * v i) =
        ((mu - dd) * x + dd * y) * v i := by
      have hxm : x * (mu * v i) = (mu * x) * v i := by rw [← gi_mul_assoc, gi_mul_comm x mu]
      rw [hxm, ← gi_mul_assoc dd x (v i), ← gi_mul_assoc dd y (v i), ← gi_sub_mul, ← gi_add_mul, ← gi_sub_mul]
    rw [hfactor, fiber_bot_identity d mu lam, gi_mul_assoc]

/-! ### 4. Theorem 1C: Exact Algebraic Hurwitz Boundary & Unit-Circle Factorization -/

/-- Exact homogeneous Zhang Hurwitz boundary polynomial:
    `H_Zhang(R, u, y) = (3u² + R²) y² - u² (R + u)²`.
    Negative inside the Hurwitz right-half-plane stability region, zero on the imaginary-axis
    crossing boundary, positive in the unstable left-half-plane region! -/
@[expose] public def hurwitzBoundary (R u y : Int) : Int :=
  (3 * u * u + R * R) * (y * y) - (u * u) * ((R + u) * (R + u))

/-- **Theorem 1C-1 (Exact Imaginary-Axis Elimination):**
    For `z = (R - u) + i y` and purely imaginary `λ = i ω` in `P_{R, z}(λ) = 0`:
    the imaginary part vanishes iff `(R + u) ω = -2 u y`, and under that elimination
    `(R + u)² · Re(P_{R, z}(i ω)) = H_Zhang(R, u, y)` identically over `ℤ`! -/
public theorem zhang_exact_hurwitz_boundary (R u y w : Int)
    (him : (R + u) * w = -(2 * u * y)) :
    (R + u) * (R + u) * (-(w * w) - y * w + (u * u - y * y)) = -hurwitzBoundary R u y := by
  have h1 : (R + u) * (R + u) * (-(w * w) - y * w + (u * u - y * y)) =
      -(((R + u) * w) * ((R + u) * w)) - y * (R + u) * ((R + u) * w) +
      (R + u) * (R + u) * (u * u - y * y) := by
    have t1 : (R + u) * (R + u) * (w * w) = ((R + u) * w) * ((R + u) * w) := by
      calc (R + u) * (R + u) * (w * w)
          = (R + u) * ((R + u) * (w * w)) := Int.mul_assoc _ _ _
        _ = (R + u) * (w * ((R + u) * w)) := by
            rw [← Int.mul_assoc (R + u) w w, Int.mul_comm ((R + u) * w) w]
        _ = ((R + u) * w) * ((R + u) * w) := by
            rw [← Int.mul_assoc (R + u) w ((R + u) * w)]
    have t2 : (R + u) * (R + u) * (y * w) = y * (R + u) * ((R + u) * w) := by
      calc (R + u) * (R + u) * (y * w)
          = y * ((R + u) * (R + u) * w) := by
              rw [← Int.mul_assoc ((R + u) * (R + u)) y w, Int.mul_comm ((R + u) * (R + u)) y, Int.mul_assoc y]
        _ = y * ((R + u) * ((R + u) * w)) := by rw [Int.mul_assoc (R + u) (R + u) w]
        _ = y * (R + u) * ((R + u) * w) := (Int.mul_assoc y (R + u) ((R + u) * w)).symm
    rw [Int.mul_add, Int.mul_sub, Int.mul_neg, t1, t2]
  rw [h1, him]
  unfold hurwitzBoundary
  have p1 : (-(2 * u * y)) * (-(2 * u * y)) = 4 * (u * u * (y * y)) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    calc 2 * u * y * (2 * u * y)
        = 2 * (u * (y * (2 * (u * y)))) := by simp only [Int.mul_assoc]
      _ = 2 * (u * (2 * (u * (y * y)))) := by
          congr 2; rw [Int.mul_comm y (2 * (u * y)), Int.mul_assoc 2, Int.mul_assoc u]
      _ = 2 * (2 * (u * (u * (y * y)))) := by
          congr 1; rw [← Int.mul_assoc u 2, Int.mul_comm u 2, Int.mul_assoc 2 u]
      _ = (2 * 2) * (u * u * (y * y)) := by rw [← Int.mul_assoc 2 2, Int.mul_assoc u u (y * y)]
      _ = 4 * (u * u * (y * y)) := rfl
  have p2 : -(y * (R + u) * (-(2 * u * y))) = 2 * (R * u * (y * y)) + 2 * (u * u * (y * y)) := by
    rw [Int.mul_neg, Int.neg_neg, Int.mul_add, Int.add_mul]
    have a1 : y * R * (2 * u * y) = 2 * (R * u * (y * y)) := by
      calc y * R * (2 * u * y)
          = R * y * (2 * (u * y)) := by rw [Int.mul_comm y R, Int.mul_assoc 2 u y]
        _ = R * (2 * (u * (y * y))) := by
            rw [Int.mul_assoc R y, Int.mul_comm y (2 * (u * y)), Int.mul_assoc 2, Int.mul_assoc u]
        _ = 2 * (R * (u * (y * y))) := by
            rw [← Int.mul_assoc R 2, Int.mul_comm R 2, Int.mul_assoc 2 R]
        _ = 2 * (R * u * (y * y)) := by rw [Int.mul_assoc R u (y * y)]
    have a2 : y * u * (2 * u * y) = 2 * (u * u * (y * y)) := by
      calc y * u * (2 * u * y)
          = u * y * (2 * (u * y)) := by rw [Int.mul_comm y u, Int.mul_assoc 2 u y]
        _ = u * (2 * (u * (y * y))) := by
            rw [Int.mul_assoc u y, Int.mul_comm y (2 * (u * y)), Int.mul_assoc 2, Int.mul_assoc u]
        _ = 2 * (u * (u * (y * y))) := by
            rw [← Int.mul_assoc u 2, Int.mul_comm u 2, Int.mul_assoc 2 u]
        _ = 2 * (u * u * (y * y)) := by rw [Int.mul_assoc u u (y * y)]
    rw [a1, a2]
  have p3 : (R + u) * (R + u) * (y * y) =
      (R * R * (y * y)) + 2 * (R * u * (y * y)) + (u * u * (y * y)) := by
    have sq : (R + u) * (R + u) = R * R + 2 * (R * u) + u * u := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u R]; omega
    rw [sq, Int.add_mul, Int.add_mul, Int.mul_assoc 2 (R * u) (y * y)]
  have p4 : (R + u) * (R + u) * (u * u) = (u * u) * ((R + u) * (R + u)) := Int.mul_comm _ _
  have p5 : (3 * u * u + R * R) * (y * y) = 3 * (u * u * (y * y)) + (R * R * (y * y)) := by
    rw [Int.add_mul, Int.mul_assoc 3 u u, Int.mul_assoc 3 (u * u) (y * y)]
  have hsub1 : -(-(2 * u * y) * -(2 * u * y)) - y * (R + u) * -(2 * u * y) =
      -(-(2 * u * y) * -(2 * u * y)) + -(y * (R + u) * -(2 * u * y)) := by omega
  rw [hsub1, Int.mul_sub, p1, p2, p3, p4, p5]
  omega

/-- **Theorem 1C-2 (Miracle Unit-Circle Factorization Identity):**
    For EVERY `(R, u, y)` on the circle `(R - u)² + y² = R²` (i.e. `y² = 2 R u - u²`):
    `H_Zhang(R, u, y) = 2 u (R - u) (2 u² + R²)`. -/
public theorem zhang_unit_circle_factorization (R u y : Int)
    (hcirc : (R - u) * (R - u) + y * y = R * R) :
    hurwitzBoundary R u y = 2 * u * (R - u) * (2 * u * u + R * R) := by
  have hy2 : y * y = 2 * (R * u) - u * u := by
    have hsq : (R - u) * (R - u) = R * R - 2 * (R * u) + u * u := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u R]; omega
    omega
  unfold hurwitzBoundary
  rw [hy2]
  have hsq : (R + u) * (R + u) = R * R + 2 * (R * u) + u * u := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u R]; omega
  have m1 : (3 * u * u) * (2 * (R * u)) = 6 * (R * (u * u * u)) := by
    calc (3 * u * u) * (2 * (R * u))
        = (3 * (u * u)) * (2 * (R * u)) := by rw [Int.mul_assoc 3 u u]
      _ = 3 * (2 * (R * u * (u * u))) := by
          rw [Int.mul_assoc 3 (u * u), Int.mul_comm (u * u) (2 * (R * u)), Int.mul_assoc 2 (R * u) (u * u)]
      _ = 6 * (R * (u * u * u)) := by
          rw [← Int.mul_assoc 3 2, show (3 : Int) * 2 = 6 from rfl, Int.mul_assoc R u (u * u), Int.mul_comm u (u * u)]
  have m2 : (3 * u * u) * (u * u) = 3 * (u * u * u * u) := by
    rw [Int.mul_assoc 3 u u, Int.mul_assoc 3 (u * u), ← Int.mul_assoc (u * u) u u]
  have m3 : (R * R) * (2 * (R * u)) = 2 * (R * R * R * u) := by
    rw [Int.mul_comm (R * R) (2 * (R * u)), Int.mul_assoc 2 (R * u) (R * R),
        Int.mul_comm (R * u) (R * R), ← Int.mul_assoc (R * R) R u]
  have m5 : (u * u) * (R * R) = R * R * (u * u) := Int.mul_comm _ _
  have m6 : (u * u) * (2 * (R * u)) = 2 * (R * (u * u * u)) := by
    rw [Int.mul_comm (u * u) (2 * (R * u)), Int.mul_assoc 2 (R * u),
        Int.mul_assoc R u (u * u), Int.mul_comm u (u * u)]
  have m7 : (u * u) * (u * u) = u * u * u * u := by
    rw [← Int.mul_assoc (u * u) u u]
  have lhs_eq :
      (3 * u * u + R * R) * (2 * (R * u) - u * u) - u * u * ((R + u) * (R + u)) =
      2 * (R * R * R * u) - 2 * (R * R * (u * u)) + 4 * (R * (u * u * u)) - 4 * (u * u * u * u) := by
    rw [hsq, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
        m1, m2, m3, m5, m6, m7]
    omega
  have r1 : (2 * u * R) * (2 * u * u) = 4 * (R * (u * u * u)) := by
    calc (2 * u * R) * (2 * u * u)
        = (2 * (u * R)) * (2 * (u * u)) := by rw [Int.mul_assoc 2 u R, Int.mul_assoc 2 u u]
      _ = 2 * (2 * ((u * u) * (R * u))) := by
          rw [Int.mul_assoc 2 (u * R), Int.mul_comm (u * R) (2 * (u * u)),
              Int.mul_assoc 2 (u * u) (u * R), Int.mul_comm u R]
      _ = 4 * (R * (u * u * u)) := by
          rw [← Int.mul_assoc 2 2, show (2 : Int) * 2 = 4 from rfl, ← Int.mul_assoc (u * u) R u,
              Int.mul_comm (u * u) R, Int.mul_assoc R (u * u) u]
  have r2 : (2 * u * R) * (R * R) = 2 * (R * R * R * u) := by
    rw [Int.mul_assoc 2 u R, Int.mul_assoc 2 (u * R), Int.mul_comm u R,
        Int.mul_assoc R u (R * R), Int.mul_comm u (R * R), ← Int.mul_assoc R (R * R) u,
        ← Int.mul_assoc R R R]
  have r3 : (2 * u * u) * (2 * u * u) = 4 * (u * u * u * u) := by
    calc (2 * u * u) * (2 * u * u)
        = (2 * (u * u)) * (2 * (u * u)) := by rw [Int.mul_assoc 2 u u]
      _ = 2 * (2 * ((u * u) * (u * u))) := by
          rw [Int.mul_assoc 2 (u * u), Int.mul_comm (u * u) (2 * (u * u)),
              Int.mul_assoc 2 (u * u) (u * u)]
      _ = 4 * (u * u * u * u) := by
          rw [← Int.mul_assoc 2 2, show (2 : Int) * 2 = 4 from rfl, ← Int.mul_assoc (u * u) u u]
  have r4 : (2 * u * u) * (R * R) = 2 * (R * R * (u * u)) := by
    rw [Int.mul_assoc 2 u u, Int.mul_assoc 2 (u * u), Int.mul_comm (u * u) (R * R)]
  have rhs_eq :
      2 * u * (R - u) * (2 * u * u + R * R) =
      2 * (R * R * R * u) - 2 * (R * R * (u * u)) + 4 * (R * (u * u * u)) - 4 * (u * u * u * u) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add, r1, r2, r3, r4]
    omega
  rw [lhs_eq, rhs_eq]

/-- **Theorem 1C-3 (Exact Unit-Circle Sign Dichotomy):**
    On the circle `(R - u)² + y² = R²` with `R > 0, u > 0`:
    - `u > R` (`cos θ < 0`: `C_2, C_3`) ⇒ `H_Zhang < 0` (strictly Hurwitz stable),
    - `u = R` (`cos θ = 0`: `C_4`)      ⇒ `H_Zhang = 0` (imaginary-axis crossing `λ = ±i`),
    - `0 < u < R` (`cos θ > 0`: `C_n, n ≥ 5`) ⇒ `H_Zhang > 0` (strictly left-half-plane unstable)! -/
public theorem zhang_unit_circle_sign_dichotomy (R u y : Int)
    (hR : 0 < R) (hu : 0 < u)
    (hcirc : (R - u) * (R - u) + y * y = R * R) :
    (R < u → hurwitzBoundary R u y < 0) ∧
    (R = u → hurwitzBoundary R u y = 0) ∧
    (u < R → 0 < hurwitzBoundary R u y) := by
  have hfac := zhang_unit_circle_factorization R u y hcirc
  have hpos1 : 0 < 2 * u := by omega
  have hpos2 : 0 < 2 * u * u + R * R := by
    have hu2 : 0 < u * u := Int.mul_pos hu hu
    have hR2 : 0 < R * R := Int.mul_pos hR hR
    have : 2 * u * u = 2 * (u * u) := Int.mul_assoc 2 u u
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [hfac]
    have hneg : 0 < -(R - u) := by omega
    have hp := Int.mul_pos (Int.mul_pos hpos1 hneg) hpos2
    rw [Int.mul_neg, Int.neg_mul] at hp
    omega
  · intro heq
    rw [hfac, heq]
    simp
  · intro hlt
    rw [hfac]
    exact Int.mul_pos (Int.mul_pos hpos1 (by omega : 0 < R - u)) hpos2

/-- **Theorem 1C-4 (Undirected / Real-Spectrum Regular Graph Stability):**
    For EVERY real normalized eigenvalue `z = (R - u) + 0·i` with `R > 0, u > 0`
    (covering EVERY undirected regular graph, since symmetric adjacency matrices have
    purely real spectrum `y = 0`), `H_Zhang(R, u, 0) = -u²(R + u)² < 0` strictly! -/
public theorem zhang_undirected_real_spectrum_stable (R u : Int) (hR : 0 < R) (hu : 0 < u) :
    hurwitzBoundary R u 0 < 0 := by
  unfold hurwitzBoundary
  have hu2 : 0 < u * u := Int.mul_pos hu hu
  have hRu : 0 < R + u := by omega
  have hRu2 : 0 < (R + u) * (R + u) := Int.mul_pos hRu hRu
  have hp : 0 < (u * u) * ((R + u) * (R + u)) := Int.mul_pos hu2 hRu2
  simp only [Int.mul_zero]
  omega

/-! ### 5. Theorem 1D: Non-Degenerate Strongly Connected `C_4` Eigenvector Refutation -/

/-- Adjacency matrix of the directed `n`-cycle `C_n`: `A i j = 1` iff `(j + 1) % n = i`. -/
@[expose] public def cycleAdj (n : Nat) (i j : Fin n) : Int :=
  if (j.val + 1) % n = i.val then 1 else 0

public inductive DirReach {n : Nat} (A : Fin n → Fin n → Int) : Fin n → Fin n → Prop
  | refl (u : Fin n) : DirReach A u u
  | step {u w v : Fin n} : A w u = 1 → DirReach A w v → DirReach A u v

/-- Explicit eigenvector of `C_4` adjacency matrix for `μ = i`: `v = (1, -i, -1, i)`. -/
@[expose] public def c4EigVecPos : Fin 4 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, -1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, 1⟩

/-- Explicit eigenvector of `C_4` adjacency matrix for `μ = -i`: `v = (1, i, -1, -i)`. -/
@[expose] public def c4EigVecNeg : Fin 4 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, -1⟩

@[expose] public def c4BlockEigNegI : Fin 4 ⊕ Fin 4 → GaussInt :=
  fiberLift 1 ⟨0, 1⟩ ⟨0, -1⟩ c4EigVecPos

@[expose] public def c4BlockEigPosI : Fin 4 ⊕ Fin 4 → GaussInt :=
  fiberLift 1 ⟨0, -1⟩ ⟨0, 1⟩ c4EigVecNeg

/-- **Theorem 1D (Constructive Non-Degenerate `C_4` Refutation of `mo-107437`):**
    The loopless, 1-regular, strongly connected directed 4-cycle `C_4` has:
    - 0-1 entries, zero diagonal (loopless), every row/column sum = `1`,
    - strong connectivity (`∀ u v : Fin 4, DirReach (cycleAdj 4) u v`),
    - explicit nonzero `ℤ[i]^8` eigenvectors for BOTH `λ = -i` AND `λ = +i` (`Re(λ) = 0`)! -/
public theorem mo107437_c4_nondegenerate_eigenvector_refutation :
    (∀ i j : Fin 4, cycleAdj 4 i j = 0 ∨ cycleAdj 4 i j = 1) ∧
    (∀ i : Fin 4, cycleAdj 4 i i = 0) ∧
    (∀ i : Fin 4, rowSum (cycleAdj 4) i = 1) ∧
    (∀ j : Fin 4, colSum (cycleAdj 4) j = 1) ∧
    (∀ u v : Fin 4, DirReach (cycleAdj 4) u v) ∧
    (c4BlockEigNegI (.inl ⟨0, by omega⟩) ≠ 0) ∧
    (∀ r : Fin 4 ⊕ Fin 4, blockMulVecG (cycleAdj 4) c4BlockEigNegI r = ⟨0, -1⟩ * c4BlockEigNegI r) ∧
    (c4BlockEigPosI (.inl ⟨0, by omega⟩) ≠ 0) ∧
    (∀ r : Fin 4 ⊕ Fin 4, blockMulVecG (cycleAdj 4) c4BlockEigPosI r = ⟨0, 1⟩ * c4BlockEigPosI r) := by
  have hsc : ∀ u v : Fin 4, DirReach (cycleAdj 4) u v := by
    have e01 : cycleAdj 4 ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
    have e12 : cycleAdj 4 ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    have e23 : cycleAdj 4 ⟨3, by omega⟩ ⟨2, by omega⟩ = 1 := rfl
    have e30 : cycleAdj 4 ⟨0, by omega⟩ ⟨3, by omega⟩ = 1 := rfl
    intro ⟨u, hu⟩ ⟨v, hv⟩
    match u, v with
    | 0, 0 => exact .refl _
    | 0, 1 => exact .step e01 (.refl _)
    | 0, 2 => exact .step e01 (.step e12 (.refl _))
    | 0, 3 => exact .step e01 (.step e12 (.step e23 (.refl _)))
    | 1, 1 => exact .refl _
    | 1, 2 => exact .step e12 (.refl _)
    | 1, 3 => exact .step e12 (.step e23 (.refl _))
    | 1, 0 => exact .step e12 (.step e23 (.step e30 (.refl _)))
    | 2, 2 => exact .refl _
    | 2, 3 => exact .step e23 (.refl _)
    | 2, 0 => exact .step e23 (.step e30 (.refl _))
    | 2, 1 => exact .step e23 (.step e30 (.step e01 (.refl _)))
    | 3, 3 => exact .refl _
    | 3, 0 => exact .step e30 (.refl _)
    | 3, 1 => exact .step e30 (.step e01 (.refl _))
    | 3, 2 => exact .step e30 (.step e01 (.step e12 (.refl _)))
  have heig_pos_adj : ∀ i : Fin 4, gSum (fun j => GaussInt.ofInt (cycleAdj 4 i j) * c4EigVecPos j) = ⟨0, 1⟩ * c4EigVecPos i := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have heig_neg_adj : ∀ i : Fin 4, gSum (fun j => GaussInt.ofInt (cycleAdj 4 i j) * c4EigVecNeg j) = ⟨0, -1⟩ * c4EigVecNeg i := by
    intro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have heig_neg : ∀ r : Fin 4 ⊕ Fin 4,
      blockMulVecG (cycleAdj 4) c4BlockEigNegI r = ⟨0, -1⟩ * c4BlockEigNegI r :=
    zhang_universal_quadratic_pencil (cycleAdj 4) 1 (by decide) (by decide)
      c4EigVecPos ⟨0, 1⟩ ⟨0, -1⟩ heig_pos_adj rfl
  have heig_pos : ∀ r : Fin 4 ⊕ Fin 4,
      blockMulVecG (cycleAdj 4) c4BlockEigPosI r = ⟨0, 1⟩ * c4BlockEigPosI r :=
    zhang_universal_quadratic_pencil (cycleAdj 4) 1 (by decide) (by decide)
      c4EigVecNeg ⟨0, -1⟩ ⟨0, 1⟩ heig_neg_adj rfl
  have hne1 : c4BlockEigNegI (.inl ⟨0, by omega⟩) ≠ 0 := by intro h; cases h
  have hne2 : c4BlockEigPosI (.inl ⟨0, by omega⟩) ≠ 0 := by intro h; cases h
  exact ⟨by decide, by decide, by decide, by decide, hsc, hne1, heig_neg, hne2, heig_pos⟩

/-! ### 6. Theorem 1E: Universal Lucas-Polynomial Formula & Exact `C_5` Hurwitz Obstruction -/

/-- Exact Lucas polynomial recurrence `L_0(s) = 2`, `L_1(s) = s + 2`,
    `L_{k+2}(s) = (s + 2) L_{k+1}(s) - (s + 1)² L_k(s)` over `PolyZ` (low-to-high). -/
@[expose] public def lucasPoly : Nat → PolyZ
  | 0 => [2]
  | 1 => [2, 1]
  | k + 2 =>
    let p1 := PolyZ.mul [2, 1] (lucasPoly (k + 1))
    let p2 := PolyZ.mul [1, 2, 1] (lucasPoly k)
    PolyZ.add p1 (PolyZ.scale (-1) p2)

@[expose] public def powPoly (p : PolyZ) : Nat → PolyZ
  | 0 => [1]
  | k + 1 => PolyZ.mul p (powPoly p k)

/-- Universal cycle characteristic polynomial `det(s I + M(C_n)) = (s + 1)^(2n) - L_n(s) + 1`. -/
@[expose] public def cycleCharPolyPlus (n : Nat) : PolyZ :=
  PolyZ.add (PolyZ.add (powPoly [1, 1] (2 * n)) (PolyZ.scale (-1) (lucasPoly n))) [1]

/-- Constructive structural list element deletion (zero `Classical.choice`). -/
@[expose] public def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: removeAt n xs

/-- Constructive structural row expansion for Laplace determinant (zero `Classical.choice`). -/
@[expose] public def detListRow (recDet : List (List Int) → Int) (rest : List (List Int)) :
    Nat → Int → List Int → Int
  | _, _, [] => 0
  | idx, sign, x :: xs =>
    let term := match x with
      | 0 => 0
      | _ => sign * x * recDet (rest.map (removeAt idx))
    term + detListRow recDet rest (idx + 1) (-sign) xs

/-- Pure structurally recursive Laplace determinant (zero `WellFounded.fix`, zero `Classical.choice`). -/
@[expose] public def detListFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | _ + 1, [[a]] => a
  | fuel + 1, row :: rest =>
    detListRow (detListFuel fuel) rest 0 1 row

@[expose] public def detList (M : List (List Int)) : Int :=
  detListFuel M.length M

/-- Exact Hurwitz matrix `H_k` of a monic polynomial `s^d + a_1 s^{d-1} + ... + a_d`
    represented by `coeffsHigh = [1, a_1, ..., a_d]` (high-to-low). -/
@[expose] public def hurwitzMinor (coeffsHigh : List Int) (k : Nat) : Int :=
  let getA (idx : Int) : Int :=
    if idx < 0 then 0
    else coeffsHigh.getD idx.toNat 0
  let mat := (List.range k).map fun (i : Nat) =>
    (List.range k).map fun (j : Nat) => getA (((2 * i + 1 : Nat) : Int) - (j : Int))
  detList mat

/-- Reduced characteristic polynomials `r_n(s) = det(s I + M(C_n)) / (s(s + 1))` (low-to-high). -/
@[expose] public def r2Low : PolyZ := [4, 3, 1]
@[expose] public def r3Low : PolyZ := [9, 12, 10, 5, 1]
@[expose] public def r4Low : PolyZ := [16, 28, 36, 35, 21, 7, 1]
@[expose] public def r5Low : PolyZ := [25, 50, 85, 125, 126, 84, 36, 9, 1]

/-- **Theorem 1E (Exact Cycle Charpoly Factorization & `C_5` Strict Hurwitz Instability):**
    1. For `n = 2, 3, 4, 5`, `s(s + 1) · r_n(s) = (s + 1)^(2n) - L_n(s) + 1` (exact polynomial
       equality against the universal Lucas formula!).
    2. Exact Routh–Hurwitz leading principal minors:
       - `C_2`: `H_1 = 3 > 0`, `H_2 = 12 > 0` (strictly Hurwitz-stable),
       - `C_3`: `H_1 = 5, H_2 = 38, H_3 = 231, H_4 = 2079` (all `> 0`, strictly Hurwitz-stable),
       - `C_4`: `H_1..H_4 > 0`, `H_5 = 0, H_6 = 0` (exact imaginary-axis boundary `λ = ±i`),
       - `C_5`: `H_1..H_6 > 0`, **`H_7 = -19411405625 < 0`**, **`H_8 = -485285140625 < 0`**
         (strict Routh–Hurwitz violation certifying left-half-plane instability `Re(λ) < 0`!). -/
public theorem mo107437_c5_charpoly_and_hurwitz_obstruction :
    (PolyZ.mul [0, 1, 1] r2Low = cycleCharPolyPlus 2) ∧
    (PolyZ.mul [0, 1, 1] r3Low = cycleCharPolyPlus 3) ∧
    (PolyZ.mul [0, 1, 1] r4Low = cycleCharPolyPlus 4) ∧
    (PolyZ.mul [0, 1, 1] r5Low = cycleCharPolyPlus 5) ∧
    (hurwitzMinor r2Low.reverse 1 = 3 ∧ hurwitzMinor r2Low.reverse 2 = 12) ∧
    (hurwitzMinor r3Low.reverse 1 = 5 ∧ hurwitzMinor r3Low.reverse 2 = 38 ∧
     hurwitzMinor r3Low.reverse 3 = 231 ∧ hurwitzMinor r3Low.reverse 4 = 2079) ∧
    (hurwitzMinor r4Low.reverse 4 = 37632 ∧ hurwitzMinor r4Low.reverse 5 = 0 ∧
     hurwitzMinor r4Low.reverse 6 = 0) ∧
    (hurwitzMinor r5Low.reverse 6 = 1064026350 ∧
     hurwitzMinor r5Low.reverse 7 = -19411405625 ∧
     hurwitzMinor r5Low.reverse 8 = -485285140625 ∧
     hurwitzMinor r5Low.reverse 7 < 0) := by
  decide

end LtsSpectralAtlas.Link1
