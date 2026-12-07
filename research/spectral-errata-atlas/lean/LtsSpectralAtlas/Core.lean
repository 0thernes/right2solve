module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# LtsSpectralAtlas.Core — Zero-Mathlib Exact Arithmetic Primitives

Provides constructive, zero-`Classical.choice` primitives over:
1. Finite sums `finSum` over `Fin n → Int` (with exact algebraic laws),
2. Exact Gaussian integers `GaussInt` (`ℤ[i]`) for complex spectral eigenvectors,
3. Exact finite-field prime arithmetic over `Fin p`,
4. Exact polynomials over `ℤ` (`PolyZ := List Int`) with evaluation and multiplication,
5. Exact unreduced rational pairs `QPair` (`num : Int`, `den : Nat`, `den > 0`) for exact
   denominator-preserving arithmetic with zero `Classical.choice` and zero `Quot`.
-/

namespace LtsSpectralAtlas

/-! ### 1. Constructive finite sums over `Fin n → Int` -/

@[expose] public def finSumGo {n : Nat} (f : Fin n → Int) : (k : Nat) → k ≤ n → Int → Int
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    finSumGo f k (Nat.le_of_succ_le hk) (acc + f ⟨k, hk⟩)

@[expose] public def finSum {n : Nat} (f : Fin n → Int) : Int :=
  finSumGo f n (Nat.le_refl n) 0

public theorem finSum_go_acc {n : Nat} (f : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n) (a b : Int),
      finSumGo f k hk (a + b) = a + finSumGo f k hk b
  | 0, _, _, _ => rfl
  | k + 1, hk, a, b => by
    simp only [finSumGo]
    rw [Int.add_assoc, finSum_go_acc f k (Nat.le_of_succ_le hk) a (b + f ⟨k, hk⟩)]

public theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ n), finSumGo (fun _ : Fin n => (0 : Int)) k hk 0 = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [finSumGo, Int.add_zero]
      exact ih (Nat.le_of_succ_le hk)
  exact h n (Nat.le_refl n)

public theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ n),
      finSumGo (fun i => f i + g i) k hk 0 = finSumGo f k hk 0 + finSumGo g k hk 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [finSumGo, Int.zero_add]
      have hk' := Nat.le_of_succ_le hk
      rw [show f ⟨k, hk⟩ + g ⟨k, hk⟩ = (f ⟨k, hk⟩ + g ⟨k, hk⟩) + 0 by omega]
      rw [finSum_go_acc (fun i => f i + g i) k hk' (f ⟨k, hk⟩ + g ⟨k, hk⟩) 0]
      rw [show f ⟨k, hk⟩ = f ⟨k, hk⟩ + 0 by omega]
      rw [finSum_go_acc f k hk' (f ⟨k, hk⟩) 0]
      rw [show g ⟨k, hk⟩ = g ⟨k, hk⟩ + 0 by omega]
      rw [finSum_go_acc g k hk' (g ⟨k, hk⟩) 0]
      rw [ih hk']
      omega
  exact h n (Nat.le_refl n)

public theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ n),
      finSumGo (fun i => -f i) k hk 0 = -finSumGo f k hk 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [finSumGo, Int.zero_add]
      have hk' := Nat.le_of_succ_le hk
      rw [show -f ⟨k, hk⟩ = -f ⟨k, hk⟩ + 0 by omega]
      rw [finSum_go_acc (fun i => -f i) k hk' (-f ⟨k, hk⟩) 0]
      rw [show f ⟨k, hk⟩ = f ⟨k, hk⟩ + 0 by omega]
      rw [finSum_go_acc f k hk' (f ⟨k, hk⟩) 0]
      rw [ih hk']
      omega
  exact h n (Nat.le_refl n)

public theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; omega
  rw [h1, finSum_add, finSum_neg]
  omega

public theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ n),
      finSumGo (fun i => c * f i) k hk 0 = c * finSumGo f k hk 0 := by
    intro k
    induction k with
    | zero => intro _; simp [finSumGo]
    | succ k ih =>
      intro hk
      simp only [finSumGo, Int.zero_add]
      have hk' := Nat.le_of_succ_le hk
      have hL := finSum_go_acc (fun i => c * f i) k hk' (c * f ⟨k, hk⟩) 0
      rw [Int.add_zero] at hL
      have hR := finSum_go_acc f k hk' (f ⟨k, hk⟩) 0
      rw [Int.add_zero] at hR
      rw [hL, hR, ih hk', Int.mul_add]
  exact h n (Nat.le_refl n)

public theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := by
    funext i; exact Int.mul_comm (f i) c
  rw [h1, finSum_mul_left, Int.mul_comm]

public theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

public theorem finSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ n) (acc : Int), 0 ≤ acc → 0 ≤ finSumGo f k hk acc := by
    intro k
    induction k with
    | zero => intro _ _ ha; exact ha
    | succ k ih =>
      intro hk acc ha
      simp only [finSumGo]
      have hfk := hf ⟨k, hk⟩
      exact ih (Nat.le_of_succ_le hk) (acc + f ⟨k, hk⟩) (by omega)
  exact h n (Nat.le_refl n) 0 (by omega)

public theorem finSum_eq_zero_of_nonneg {n : Nat} (f : Fin n → Int)
    (hf : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  unfold finSum at hsum
  have h : ∀ (k : Nat) (hk : k ≤ n) (acc : Int),
      0 ≤ acc → finSumGo f k hk acc = 0 →
      acc = 0 ∧ ∀ (j : Nat) (hj : j < k), f ⟨j, Nat.lt_of_lt_of_le hj hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ acc _ h0
      exact ⟨h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro hk acc ha h0
      simp only [finSumGo] at h0
      have hfk := hf ⟨k, hk⟩
      have ⟨hacc, hj⟩ := ih (Nat.le_of_succ_le hk) (acc + f ⟨k, hk⟩) (by omega) h0
      refine ⟨by omega, fun j hlt => ?_⟩
      by_cases heq : j = k
      · subst heq; omega
      · exact hj j (by omega)
  have ⟨_, hall⟩ := h n (Nat.le_refl n) 0 (by omega) hsum
  intro ⟨j, hj⟩
  exact hall j hj

public theorem finSum_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  unfold finSum
  have h : ∀ (m : Nat) (hm : m ≤ n),
      finSumGo (fun i : Fin n => if i = k then v else 0) m hm 0 =
        if k.val < m then v else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [finSumGo]
    | succ m ih =>
      intro hm
      simp only [finSumGo, Int.zero_add]
      have hm' := Nat.le_of_succ_le hm
      by_cases hkm : k.val = m
      · have hfin : (⟨m, hm⟩ : Fin n) = k := Fin.ext hkm.symm
        simp only [hfin, ↓reduceIte]
        have hacc := finSum_go_acc (fun i : Fin n => if i = k then v else 0) m hm' v 0
        rw [Int.add_zero] at hacc
        rw [hacc, ih hm']
        have hlt : ¬ (k.val < m) := by omega
        have hlt2 : k.val < m + 1 := by omega
        simp [hlt, hlt2]
      · have hfin : (⟨m, hm⟩ : Fin n) ≠ k := fun he => hkm (congrArg Fin.val he).symm
        simp only [hfin, ↓reduceIte]
        rw [ih hm']
        by_cases hlt : k.val < m
        · have hlt2 : k.val < m + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (k.val < m + 1) := by omega
          simp [hlt, hlt2]
  rw [h n (Nat.le_refl n)]
  simp [k.isLt]

public theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  unfold finSum
  have h : ∀ (k : Nat) (hk : k ≤ m),
      finSumGo (fun i => finSumGo (fun j => f i j) n (Nat.le_refl n) 0) k hk 0 =
      finSumGo (fun j => finSumGo (fun i => f i j) k hk 0) n (Nat.le_refl n) 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [finSumGo]
      exact (finSum_zero (n := n)).symm
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      simp only [finSumGo, Int.zero_add]
      have haccL := finSum_go_acc (fun i => finSumGo (fun j => f i j) n (Nat.le_refl n) 0)
        k hk' (finSumGo (fun j => f ⟨k, hk⟩ j) n (Nat.le_refl n) 0) 0
      rw [Int.add_zero] at haccL
      rw [haccL, ih hk']
      have hstep : ∀ j : Fin n,
          finSumGo (fun i => f i j) k hk' (f ⟨k, hk⟩ j) =
          f ⟨k, hk⟩ j + finSumGo (fun i => f i j) k hk' 0 := by
        intro j
        have := finSum_go_acc (fun i => f i j) k hk' (f ⟨k, hk⟩ j) 0
        simpa [Int.add_zero] using this
      have hcongr :
          finSum (fun j => finSumGo (fun i => f i j) k hk' (f ⟨k, hk⟩ j)) =
          finSum (fun j => f ⟨k, hk⟩ j + finSumGo (fun i => f i j) k hk' 0) :=
        finSum_congr hstep
      have hadd := finSum_add (fun j => f ⟨k, hk⟩ j) (fun j => finSumGo (fun i => f i j) k hk' 0)
      unfold finSum at hcongr hadd
      rw [hcongr, hadd]
  exact h m (Nat.le_refl m)

/-! ### 2. Exact Gaussian integers `ℤ[i]` -/

public structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

@[expose] public def zero : GaussInt := ⟨0, 0⟩
@[expose] public def one : GaussInt := ⟨1, 0⟩
@[expose] public def I : GaussInt := ⟨0, 1⟩
@[expose] public def ofInt (a : Int) : GaussInt := ⟨a, 0⟩

@[expose] public def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
@[expose] public def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
@[expose] public def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
@[expose] public def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

public instance : Add GaussInt := ⟨add⟩
public instance : Neg GaussInt := ⟨neg⟩
public instance : Sub GaussInt := ⟨sub⟩
public instance : Mul GaussInt := ⟨mul⟩
public instance : OfNat GaussInt 0 := ⟨zero⟩
public instance : OfNat GaussInt 1 := ⟨one⟩

@[expose] public def gSum {n : Nat} (f : Fin n → GaussInt) : GaussInt :=
  ⟨finSum (fun i => (f i).re), finSum (fun i => (f i).im)⟩

public theorem ext {z w : GaussInt} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

end GaussInt

/-! ### 3. Exact integer polynomials `PolyZ := List Int` (low-to-high coefficients) -/

public abbrev PolyZ := List Int

namespace PolyZ

@[expose] public def coeff (p : PolyZ) (k : Nat) : Int :=
  match p, k with
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: ps, k + 1 => coeff ps k

@[expose] public def add : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: add ps qs

@[expose] public def scale (c : Int) (p : PolyZ) : PolyZ :=
  p.map (fun a => c * a)

@[expose] public def mul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: ps, q => add (scale a q) (0 :: mul ps q)

@[expose] public def eval (p : PolyZ) (x : Int) : Int :=
  match p with
  | [] => 0
  | a :: ps => a + x * eval ps x

@[expose] public def lin (c : Int) : PolyZ := [1, c]

@[expose] public def quadNeg (c : Int) : PolyZ := [1, 0, -c]

public theorem eval_add (p q : PolyZ) (x : Int) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b qs =>
      simp only [add, eval, ih qs]
      rw [Int.mul_add]
      omega

public theorem eval_scale (c : Int) (p : PolyZ) (x : Int) :
    eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons a ps ih =>
    simp only [scale, List.map_cons, eval]
    rw [show List.map (fun b => c * b) ps = scale c ps from rfl, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

public theorem eval_mul (p q : PolyZ) (x : Int) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a ps ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc]

public theorem coeff_add (p q : PolyZ) (k : Nat) :
    coeff (add p q) k = coeff p k + coeff q k := by
  induction p generalizing q k with
  | nil => simp [add, coeff]
  | cons a ps ih =>
    cases q with
    | nil => simp [add, coeff]
    | cons b qs =>
      cases k with
      | zero => simp [add, coeff]
      | succ k => exact ih qs k

public theorem coeff_scale (c : Int) (p : PolyZ) (k : Nat) :
    coeff (scale c p) k = c * coeff p k := by
  induction p generalizing k with
  | nil => simp [scale, coeff]
  | cons a ps ih =>
    cases k with
    | zero => simp [scale, coeff]
    | succ k => exact ih k

public theorem coeff_mul_lin (p : PolyZ) (c : Int) (k : Nat) :
    coeff (mul p [1, c]) k =
      match k with
      | 0 => coeff p 0
      | k' + 1 => coeff p (k' + 1) + c * coeff p k' := by
  induction p generalizing k with
  | nil =>
    cases k <;> simp [mul, coeff]
  | cons a ps ih =>
    cases k with
    | zero =>
      simp [mul, coeff_add, coeff_scale, coeff]
    | succ k' =>
      simp only [mul, coeff_add, coeff_scale, coeff]
      cases k' with
      | zero =>
        simp only [coeff, ih 0]
        rw [Int.mul_comm a c]
        omega
      | succ k'' =>
        simp only [coeff, ih (k'' + 1)]
        omega

public theorem coeff_mul_quadNeg (p : PolyZ) (c : Int) (k : Nat) :
    coeff (mul p [1, 0, -c]) k =
      match k with
      | 0 => coeff p 0
      | 1 => coeff p 1
      | k' + 2 => coeff p (k' + 2) - c * coeff p k' := by
  induction p generalizing k with
  | nil =>
    cases k with
    | zero => simp [mul, coeff]
    | succ k1 =>
      cases k1 <;> simp [mul, coeff]
  | cons a ps ih =>
    cases k with
    | zero => simp [mul, coeff_add, coeff_scale, coeff]
    | succ k1 =>
      cases k1 with
      | zero =>
        simp only [mul, coeff_add, coeff_scale, coeff, ih 0]
        omega
      | succ k2 =>
        cases k2 with
        | zero =>
          simp only [mul, coeff_add, coeff_scale, coeff, ih 1]
          have : a * (-c) = -(c * a) := by rw [Int.mul_neg, Int.mul_comm]
          omega
        | succ k3 =>
          simp only [mul, coeff_add, coeff_scale, coeff, ih (k3 + 2)]
          omega

end PolyZ

/-! ### 4. Exact rational pairs `QPair` (zero `Classical.choice`, zero `Quot`) -/

public structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace QPair

@[expose] public def ofInt (n : Int) : QPair := ⟨n, 1, by omega⟩

@[expose] public def mkPos (n : Int) (d : Nat) (hd : 0 < d := by omega) : QPair := ⟨n, d, hd⟩

@[expose] public def eqv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

@[expose] public def lt (a b : QPair) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

@[expose] public def le (a b : QPair) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

public instance : DecidableRel eqv := fun a b => decEq (a.num * (b.den : Int)) (b.num * (a.den : Int))
public instance : DecidableRel lt := fun a b => Int.decLt (a.num * (b.den : Int)) (b.num * (a.den : Int))
public instance : DecidableRel le := fun a b => Int.decLe (a.num * (b.den : Int)) (b.num * (a.den : Int))

@[expose] public def norm (n : Int) (d : Nat) (hd : 0 < d) : QPair :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨n, d, hd⟩

@[expose] public def add (a b : QPair) : QPair :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

@[expose] public def neg (a : QPair) : QPair :=
  ⟨-a.num, a.den, a.den_pos⟩

@[expose] public def sub (a b : QPair) : QPair :=
  add a (neg b)

@[expose] public def mul (a b : QPair) : QPair :=
  norm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

@[expose] public def inv (a : QPair) : QPair :=
  if h : a.num > 0 then
    norm (a.den : Int) a.num.natAbs (by omega)
  else if h2 : a.num < 0 then
    norm (-(a.den : Int)) a.num.natAbs (by omega)
  else
    ofInt 0

@[expose] public def div (a b : QPair) : QPair :=
  mul a (inv b)

public instance : Add QPair := ⟨add⟩
public instance : Neg QPair := ⟨neg⟩
public instance : Sub QPair := ⟨sub⟩
public instance : Mul QPair := ⟨mul⟩
public instance : Div QPair := ⟨div⟩
public instance : OfNat QPair 0 := ⟨ofInt 0⟩
public instance : OfNat QPair 1 := ⟨ofInt 1⟩

end QPair

end LtsSpectralAtlas
