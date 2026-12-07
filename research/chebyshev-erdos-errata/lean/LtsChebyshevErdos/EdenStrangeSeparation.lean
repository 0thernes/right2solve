module

/-!
# Machine-Checked Formal Separation of `Eval-stack/edens-conjecture` Variant 3 (`EmbeddedStrange`)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

@[expose] public section

namespace LtsChebyshevErdos.EdenSeparation

/-- Exact nonnegative rational number `num / den` (`den > 0`), avoiding floats and `Classical.choice`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def NNRat.zero : NNRat := ⟨0, 1, Nat.zero_lt_one⟩
def NNRat.lt (a b : NNRat) : Prop := a.num * b.den < b.num * a.den
def NNRat.le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den
def NNRat.pos (a : NNRat) : Prop := 0 < a.num

theorem NNRat.not_le_of_lt {a b : NNRat} (h : a.lt b) : ¬ b.le a := by
  unfold NNRat.lt NNRat.le at *
  omega

/-- Abstract discrete-time metric dynamical system `(X, T, d)` with exact rational metric. -/
structure DiscreteSystem (X : Type) where
  step : X → X
  dist : X → X → NNRat
  dist_self : ∀ x, (dist x x).num = 0
  dist_symm : ∀ x y, dist x y = dist y x

def iter {X : Type} (sys : DiscreteSystem X) : Nat → X → X
  | 0, x => x
  | n + 1, x => sys.step (iter sys n x)

def IsInvariant {X : Type} (sys : DiscreteSystem X) (A : X → Prop) : Prop :=
  ∀ x, A x → A (sys.step x)

def IsTopologicallyTransitive {X : Type} (sys : DiscreteSystem X) (A : X → Prop) : Prop :=
  ∀ x y, A x → A y → ∀ ε : NNRat, ε.pos →
    ∃ z, A z ∧ (sys.dist x z).lt ε ∧ ∃ n : Nat, (sys.dist (iter sys n z) y).lt ε

def IsSensitive {X : Type} (sys : DiscreteSystem X) (A : X → Prop) : Prop :=
  ∃ δ : NNRat, δ.pos ∧ ∀ x, A x → ∀ ε : NNRat, ε.pos →
    ∃ y : X, A y ∧ (sys.dist x y).lt ε ∧ ∃ n : Nat, δ.le (sys.dist (iter sys n x) (iter sys n y))

def WeakEmbeddedStrangePred {X : Type} (sys : DiscreteSystem X) (A : X → Prop)
    (dimNum dimDen : Nat) : Prop :=
  IsInvariant sys A ∧ (∃ x, A x) ∧ 0 < dimDen ∧ ¬ (dimDen ∣ dimNum)

def FaithfulStrangeAttractorPred {X : Type} (sys : DiscreteSystem X) (A : X → Prop)
    (dimNum dimDen : Nat) : Prop :=
  WeakEmbeddedStrangePred sys A dimNum dimDen ∧
  IsTopologicallyTransitive sys A ∧
  IsSensitive sys A

structure CantorCombPoint where
  fiber : Nat
  angle1 : Int
  angle2 : Int
  deriving DecidableEq

def combDistNat (p q : CantorCombPoint) : Nat :=
  10 * (if p.fiber ≥ q.fiber then p.fiber - q.fiber else q.fiber - p.fiber) +
  Int.natAbs (p.angle1 - q.angle1) +
  Int.natAbs (p.angle2 - q.angle2)

def combDist (p q : CantorCombPoint) : NNRat :=
  ⟨combDistNat p q, 1, Nat.zero_lt_one⟩

def combStep (α₁ α₂ : Int) (p : CantorCombPoint) : CantorCombPoint :=
  { fiber := p.fiber, angle1 := p.angle1 + α₁, angle2 := p.angle2 + α₂ }

theorem combDist_self (p : CantorCombPoint) : (combDist p p).num = 0 := by
  simp only [combDist, combDistNat]
  have h1 : p.angle1 - p.angle1 = 0 := Int.sub_self p.angle1
  have h2 : p.angle2 - p.angle2 = 0 := Int.sub_self p.angle2
  rw [h1, h2]
  simp

theorem combDist_symm (p q : CantorCombPoint) : combDist p q = combDist q p := by
  simp only [combDist, combDistNat]
  congr 1
  have hf : (if p.fiber ≥ q.fiber then p.fiber - q.fiber else q.fiber - p.fiber) =
            (if q.fiber ≥ p.fiber then q.fiber - p.fiber else p.fiber - q.fiber) := by
    split <;> split <;> omega
  have h1 : Int.natAbs (p.angle1 - q.angle1) = Int.natAbs (q.angle1 - p.angle1) := by
    have : p.angle1 - q.angle1 = -(q.angle1 - p.angle1) := by omega
    rw [this, Int.natAbs_neg]
  have h2 : Int.natAbs (p.angle2 - q.angle2) = Int.natAbs (q.angle2 - p.angle2) := by
    have : p.angle2 - q.angle2 = -(q.angle2 - p.angle2) := by omega
    rw [this, Int.natAbs_neg]
  rw [hf, h1, h2]

def cantorCombSystem (α₁ α₂ : Int) : DiscreteSystem CantorCombPoint where
  step := combStep α₁ α₂
  dist := combDist
  dist_self := combDist_self
  dist_symm := combDist_symm

def CantorCombAttractor : CantorCombPoint → Prop :=
  fun p => p.fiber = 0 ∨ p.fiber = 2

theorem cantorComb_iter_eq (α₁ α₂ : Int) (n : Nat) (p : CantorCombPoint) :
    iter (cantorCombSystem α₁ α₂) n p =
      { fiber := p.fiber,
        angle1 := p.angle1 + (n : Int) * α₁,
        angle2 := p.angle2 + (n : Int) * α₂ } := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, ih]
    simp only [cantorCombSystem, combStep]
    congr 1
    · rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
    · rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

/-- **Exact Isometry (Zero Lyapunov Divergence):**
    Every iterate preserves `combDist` identically, so trajectories never diverge. -/
theorem cantorComb_is_isometry (α₁ α₂ : Int) (n : Nat) (p q : CantorCombPoint) :
    (cantorCombSystem α₁ α₂).dist
      (iter (cantorCombSystem α₁ α₂) n p)
      (iter (cantorCombSystem α₁ α₂) n q) =
    (cantorCombSystem α₁ α₂).dist p q := by
  rw [cantorComb_iter_eq, cantorComb_iter_eq]
  simp only [cantorCombSystem, combDist, combDistNat]
  have h1 : (p.angle1 + (n : Int) * α₁) - (q.angle1 + (n : Int) * α₁) = p.angle1 - q.angle1 := by omega
  have h2 : (p.angle2 + (n : Int) * α₂) - (q.angle2 + (n : Int) * α₂) = p.angle2 - q.angle2 := by omega
  rw [h1, h2]

theorem cantorComb_satisfies_weak_predicate (α₁ α₂ : Int) :
    WeakEmbeddedStrangePred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 := by
  refine ⟨?_, ⟨⟨0, 0, 0⟩, Or.inl rfl⟩, by decide, by decide⟩
  intro p hp
  simp only [cantorCombSystem, combStep, CantorCombAttractor] at *
  exact hp

theorem cantorComb_not_sensitive (α₁ α₂ : Int) :
    ¬ IsSensitive (cantorCombSystem α₁ α₂) CantorCombAttractor := by
  rintro ⟨δ, hδ, hsens⟩
  obtain ⟨y, _, hlt, n, hge⟩ := hsens ⟨0, 0, 0⟩ (Or.inl rfl) δ hδ
  rw [cantorComb_is_isometry] at hge
  exact NNRat.not_le_of_lt hlt hge

theorem cantorComb_not_topologically_transitive (α₁ α₂ : Int) :
    ¬ IsTopologicallyTransitive (cantorCombSystem α₁ α₂) CantorCombAttractor := by
  intro htrans
  let x : CantorCombPoint := ⟨0, 0, 0⟩
  let y : CantorCombPoint := ⟨2, 0, 0⟩
  let ε : NNRat := ⟨5, 1, Nat.zero_lt_one⟩
  have hεpos : ε.pos := by unfold NNRat.pos; decide
  obtain ⟨z, hz, hxz, n, hzy⟩ := htrans x y (Or.inl rfl) (Or.inr rfl) ε hεpos
  rw [cantorComb_iter_eq] at hzy
  simp only [cantorCombSystem, combDist, combDistNat, NNRat.lt, x, y, ε] at hxz hzy
  rcases hz with hz0 | hz2
  · rw [hz0] at hzy
    simp at hzy
    omega
  · rw [hz2] at hxz
    simp at hxz
    omega

/-- **Headline Separation Theorem for `Eval-stack/edens-conjecture` Variant 3:** -/
theorem eden_variant3_strict_separation (α₁ α₂ : Int) :
    WeakEmbeddedStrangePred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 ∧
    ¬ FaithfulStrangeAttractorPred (cantorCombSystem α₁ α₂) CantorCombAttractor 263 100 := by
  refine ⟨cantorComb_satisfies_weak_predicate α₁ α₂, ?_⟩
  intro hfaith
  exact cantorComb_not_sensitive α₁ α₂ hfaith.2.2

/-! ## Non-Vacuity Witness: Dyadic Doubling Map Satisfies `IsSensitive` -/

structure Dyadic where
  num : Int
  shift : Nat

def dyadicDist (a b : Dyadic) : NNRat :=
  ⟨Int.natAbs (a.num * ((2 ^ b.shift : Nat) : Int) - b.num * ((2 ^ a.shift : Nat) : Int)),
   2 ^ (a.shift + b.shift),
   Nat.pow_pos (by decide)⟩

def dyadicDouble (a : Dyadic) : Dyadic :=
  { num := 2 * a.num, shift := a.shift }

theorem dyadicDist_self (a : Dyadic) : (dyadicDist a a).num = 0 := by
  simp only [dyadicDist]
  have h : a.num * ((2 ^ a.shift : Nat) : Int) - a.num * ((2 ^ a.shift : Nat) : Int) = 0 :=
    Int.sub_self _
  rw [h]; rfl

theorem dyadicDist_symm (a b : Dyadic) : dyadicDist a b = dyadicDist b a := by
  have hden : 2 ^ (a.shift + b.shift) = 2 ^ (b.shift + a.shift) := by rw [Nat.add_comm]
  have hnum : Int.natAbs (a.num * ((2 ^ b.shift : Nat) : Int) - b.num * ((2 ^ a.shift : Nat) : Int)) =
              Int.natAbs (b.num * ((2 ^ a.shift : Nat) : Int) - a.num * ((2 ^ b.shift : Nat) : Int)) := by
    have : a.num * ((2 ^ b.shift : Nat) : Int) - b.num * ((2 ^ a.shift : Nat) : Int) =
           -(b.num * ((2 ^ a.shift : Nat) : Int) - a.num * ((2 ^ b.shift : Nat) : Int)) := by omega
    rw [this, Int.natAbs_neg]
  simp only [dyadicDist, NNRat.mk.injEq]
  exact ⟨hnum, hden⟩

def doublingSystem : DiscreteSystem Dyadic where
  step := dyadicDouble
  dist := dyadicDist
  dist_self := dyadicDist_self
  dist_symm := dyadicDist_symm

theorem doubling_iter_eq (n : Nat) (a : Dyadic) :
    iter doublingSystem n a = { num := ((2 ^ n : Nat) : Int) * a.num, shift := a.shift } := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, ih]
    simp only [doublingSystem, dyadicDouble]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Int.natCast_mul]
    rw [Int.mul_assoc]
    rfl

theorem nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem doubling_is_sensitive : IsSensitive doublingSystem (fun _ => True) := by
  refine ⟨⟨1, 1, Nat.zero_lt_one⟩, by unfold NNRat.pos; decide, ?_⟩
  intro x _ ε hε
  let k := ε.den + 1
  let s := x.shift + k
  let y : Dyadic := { num := x.num * ((2 ^ k : Nat) : Int) + (1 : Int), shift := s }
  have hpow : 2 ^ s = 2 ^ x.shift * 2 ^ k := Nat.pow_add 2 x.shift k
  have hcast : ((2 ^ s : Nat) : Int) = ((2 ^ x.shift : Nat) : Int) * ((2 ^ k : Nat) : Int) := by
    rw [hpow, Int.natCast_mul]
  refine ⟨y, trivial, ?_, s, ?_⟩
  · -- Show dist x y < ε
    simp only [doublingSystem, dyadicDist, NNRat.lt, y]
    have hdiff :
        x.num * ((2 ^ s : Nat) : Int) -
          (x.num * ((2 ^ k : Nat) : Int) + (1 : Int)) * ((2 ^ x.shift : Nat) : Int) =
        -((2 ^ x.shift : Nat) : Int) := by
      rw [hcast]
      have hmul : x.num * (((2 ^ x.shift : Nat) : Int) * ((2 ^ k : Nat) : Int)) =
                  x.num * ((2 ^ k : Nat) : Int) * ((2 ^ x.shift : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((2 ^ x.shift : Nat) : Int), ← Int.mul_assoc]
      rw [hmul, Int.add_mul, Int.one_mul]
      omega
    rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast, Nat.pow_add]
    have hε1 : 1 ≤ ε.num := hε
    have hlt1 : ε.den < 2 ^ s := by
      have h1 := nat_lt_two_pow s
      omega
    have hpos : 0 < 2 ^ x.shift := Nat.pow_pos (by decide)
    calc
      2 ^ x.shift * ε.den
          < 2 ^ x.shift * 2 ^ s := Nat.mul_lt_mul_of_pos_left hlt1 hpos
      _ = 1 * (2 ^ x.shift * 2 ^ s) := (Nat.one_mul _).symm
      _ ≤ ε.num * (2 ^ x.shift * 2 ^ s) := Nat.mul_le_mul_right _ hε1
  · -- Show 1 ≤ dist (T^s x) (T^s y)
    rw [doubling_iter_eq, doubling_iter_eq]
    simp only [doublingSystem, dyadicDist, NNRat.le, y]
    have hdiff :
        ((2 ^ s : Nat) : Int) * x.num * ((2 ^ s : Nat) : Int) -
          ((2 ^ s : Nat) : Int) * (x.num * ((2 ^ k : Nat) : Int) + (1 : Int)) *
            ((2 ^ x.shift : Nat) : Int) =
        -((2 ^ s * 2 ^ x.shift : Nat) : Int) := by
      have h1 :
          ((2 ^ s : Nat) : Int) * x.num * ((2 ^ s : Nat) : Int) =
          ((2 ^ s : Nat) : Int) * (x.num * ((2 ^ k : Nat) : Int)) * ((2 ^ x.shift : Nat) : Int) := by
        calc
          ((2 ^ s : Nat) : Int) * x.num * ((2 ^ s : Nat) : Int)
              = ((2 ^ s : Nat) : Int) * x.num * (((2 ^ x.shift : Nat) : Int) * ((2 ^ k : Nat) : Int)) := by
                rw [hcast]
          _ = ((2 ^ s : Nat) : Int) * (x.num * ((2 ^ k : Nat) : Int)) * ((2 ^ x.shift : Nat) : Int) := by
                rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
                congr 1
                rw [Int.mul_comm ((2 ^ x.shift : Nat) : Int), ← Int.mul_assoc]
      rw [h1, Int.mul_add, Int.mul_one, Int.add_mul, Int.natCast_mul]
      omega
    rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast, Nat.pow_add, Nat.mul_comm (2 ^ x.shift) (2 ^ s)]
    omega

end LtsChebyshevErdos.EdenSeparation
