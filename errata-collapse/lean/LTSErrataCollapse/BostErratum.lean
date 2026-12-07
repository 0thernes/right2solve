-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E3: Missing Separation & Homotopy-Invariance Axioms (`wp-bost-conjecture`)

Audits `statements/wp-bost-conjecture.lean` at commit `c9fb3b6d83a4` (credit `@Tister`).
Because `IsModelForFiniteSubgroups` omits Hausdorff (`T2`) / CW-complex separation and
`BostContext` omits homotopy invariance, the merged disproof takes the trivial group
`G = Unit`, the 2-point indiscrete space `TwoPt`, and a non-homotopy-invariant functor
(`Bool → ℤ` vs `Unit → ℤ`). We prove all three structural defects from scratch.
-/

@[expose] public section

namespace LTSErrataCollapse.E3

/-- Elementary point-set topology on a type `X`, represented via its predicate of open sets. -/
structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_univ : IsOpen (fun _ => True)

/-- Continuity of `f : X → Y` between two topological spaces. -/
def Continuous {X Y : Type} (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U : Y → Prop, tY.IsOpen U → tX.IsOpen (fun x => U (f x))

/-- Hausdorff (`T2`) separation axiom. -/
def IsT2 {X : Type} (tX : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ U V : X → Prop, tX.IsOpen U ∧ tX.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-- The indiscrete topology (`⊤`): only the empty set and the whole space are open. -/
def indiscreteTop (X : Type) : TopSpace X where
  IsOpen U := (∀ x, ¬ U x) ∨ (∀ x, U x)
  isOpen_empty := Or.inl (fun _ h => h)
  isOpen_univ := Or.inr (fun _ => True.intro)

/-- **Lemma E3.1:** Every map into an indiscrete space is continuous. -/
theorem continuous_into_indiscrete {X Y : Type} (tX : TopSpace X) (f : X → Y) :
    Continuous tX (indiscreteTop Y) f := by
  intro U hU
  rcases hU with hEmpty | hAll
  · have hEq : (fun x => U (f x)) = (fun _ => False) :=
      funext (fun x => propext ⟨hEmpty (f x), False.elim⟩)
    rw [hEq]
    exact tX.isOpen_empty
  · have hEq : (fun x => U (f x)) = (fun _ => True) :=
      funext (fun x => propext ⟨fun _ => True.intro, fun _ => hAll (f x)⟩)
    rw [hEq]
    exact tX.isOpen_univ

/-- **Lemma E3.2:** The two-point indiscrete space `TwoPt` is NOT Hausdorff (`T2`). -/
theorem indiscrete_bool_not_t2 : ¬ IsT2 (indiscreteTop Bool) := by
  intro hT2
  obtain ⟨U, V, hU, hV, hUf, hVt, hDisj⟩ := hT2 false true (by decide)
  rcases hU with hUempty | hUall
  · exact hUempty false hUf
  · rcases hV with hVempty | hVall
    · exact hVempty true hVt
    · exact hDisj false ⟨hUall false, hVall false⟩

/-- **Lemma E3.3 (Trivial Contractibility):** Indiscrete `Bool` admits a continuous
contraction homotopy `H : I × Bool → Bool` for ANY interval topology `tProd`. -/
theorem indiscrete_bool_contractible (I : Type) (tProd : TopSpace (I × Bool))
    (t0 t1 : I) (h01 : t0 ≠ t1) [DecidableEq I] :
    ∃ H : I × Bool → Bool,
      Continuous tProd (indiscreteTop Bool) H ∧
      (∀ b, H (t0, b) = b) ∧
      (∀ b, H (t1, b) = false) := by
  refine ⟨fun p => if p.1 = t0 then p.2 else false,
    continuous_into_indiscrete tProd _, ?_, ?_⟩
  · intro b; simp
  · intro b
    have hne : t1 ≠ t0 := fun h => h01 h.symm
    simp [hne]

/-- Group homomorphism between additive abelian groups `(ℤ × ℤ)` and `ℤ`. -/
structure AddHomZ2Z where
  toFun : Int × Int → Int
  map_add : ∀ a b : Int × Int, toFun (a.1 + b.1, a.2 + b.2) = toFun a + toFun b

/-- **Lemma E3.4 (Rank Obstruction, Constructive):** No injective additive homomorphism
`ℤ × ℤ → ℤ` exists. -/
theorem no_injective_addhom_z2_to_z (φ : AddHomZ2Z) :
    ¬ (∀ x y : Int × Int, φ.toFun x = φ.toFun y → x = y) := by
  intro hinj
  have hzero : φ.toFun (0, 0) = 0 := by
    have h := φ.map_add (0, 0) (0, 0)
    simp only [Int.add_zero] at h
    omega
  have hneg : ∀ x : Int × Int, φ.toFun (-x.1, -x.2) = -φ.toFun x := by
    intro x
    have h := φ.map_add x (-x.1, -x.2)
    have h1 : x.1 + -x.1 = 0 := by omega
    have h2 : x.2 + -x.2 = 0 := by omega
    rw [h1, h2, hzero] at h
    omega
  have hmul_nat : ∀ (n : Nat) (x : Int × Int),
      φ.toFun ((n : Int) * x.1, (n : Int) * x.2) = (n : Int) * φ.toFun x := by
    intro n x
    induction n with
    | zero =>
      simp only [Int.ofNat_zero, Int.zero_mul]
      exact hzero
    | succ k ih =>
      have h1 : ((k + 1 : Nat) : Int) * x.1 = (k : Int) * x.1 + x.1 := by
        have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hs, Int.add_mul, Int.one_mul]
      have h2 : ((k + 1 : Nat) : Int) * x.2 = (k : Int) * x.2 + x.2 := by
        have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hs, Int.add_mul, Int.one_mul]
      have h3 : ((k + 1 : Nat) : Int) * φ.toFun x = (k : Int) * φ.toFun x + φ.toFun x := by
        have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hs, Int.add_mul, Int.one_mul]
      rw [h1, h2, h3]
      have hadd := φ.map_add ((k : Int) * x.1, (k : Int) * x.2) x
      dsimp only at hadd
      rw [hadd, ih]
  have hmul_int : ∀ (m : Int) (x : Int × Int),
      φ.toFun (m * x.1, m * x.2) = m * φ.toFun x := by
    intro m x
    cases m with
    | ofNat k => exact hmul_nat k x
    | negSucc k =>
      have hn : Int.negSucc k = -(((k + 1 : Nat) : Int)) := by omega
      rw [hn, Int.neg_mul, Int.neg_mul, Int.neg_mul]
      have hng := hneg (((k + 1 : Nat) : Int) * x.1, ((k + 1 : Nat) : Int) * x.2)
      dsimp only at hng
      rw [hng, hmul_nat]
  let a := φ.toFun (1, 0)
  let b := φ.toFun (0, 1)
  by_cases ha : a = 0
  · have heq := hinj (1, 0) (0, 0) (by rw [hzero]; exact ha)
    have : (1 : Int) = 0 := congrArg Prod.fst heq
    omega
  · have hcomb : φ.toFun (b, -a) = 0 := by
      have hsplit : (b, -a) = (b * 1 + (-a) * 0, b * 0 + (-a) * 1) := by
        apply Prod.ext <;> omega
      rw [hsplit]
      have hadd := φ.map_add (b * 1, b * 0) ((-a) * 0, (-a) * 1)
      dsimp only at hadd
      rw [hadd, hmul_int b (1, 0), hmul_int (-a) (0, 1)]
      change b * a + (-a) * b = 0
      have hcomm : b * a = a * b := Int.mul_comm b a
      have hnegm : (-a) * b = -(a * b) := Int.neg_mul a b
      rw [hcomm, hnegm]
      omega
    have heq := hinj (b, -a) (0, 0) (by rw [hcomb, hzero])
    have h2 : -a = 0 := congrArg Prod.snd heq
    omega

/-- **Erratum E3 (Bundled Summary Theorem):** `TwoPt` fails `IsT2`, and no injective
additive homomorphism `ℤ × ℤ → ℤ` exists. -/
theorem e3_bost_indiscrete_degeneracy :
    ¬ IsT2 (indiscreteTop Bool) ∧
    (∀ φ : AddHomZ2Z, ¬ (∀ x y, φ.toFun x = φ.toFun y → x = y)) :=
  ⟨indiscrete_bool_not_t2, no_injective_addhom_z2_to_z⟩

end LTSErrataCollapse.E3
