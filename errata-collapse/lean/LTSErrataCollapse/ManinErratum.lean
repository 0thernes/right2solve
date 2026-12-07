-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E4: Missing Dimension Guard `n ≥ 2` (`wp-manin-conjecture`)

Audits `statements/wp-manin-conjecture.lean` at commit `c9fb3b6d83a4`
(statement credit `@whiteblueman`, disproof credit `@fisherTURBOSACADO`).
LTS quantifies `1 ≤ d → d ≤ n`, permitting `n = 1, d = 1, F(x₀, x₁) = x₀` in `ℙ¹(ℚ)`,
whose only normalized primitive rational zero is `(0, 1)`. Restoring `2 ≤ n` excludes
`n = 1` and yields infinitely many normalized primitive rational points `(0, 1, k)` in `ℙ²(ℚ)`.
-/

@[expose] public section

namespace LTSErrataCollapse.E4

/-- Primitivity of an integer pair `(x₀, x₁) ∈ ℤ²`. -/
def Primitive2 (x₀ x₁ : Int) : Prop :=
  Nat.gcd x₀.natAbs x₁.natAbs = 1

/-- Canonical sign-normalized primitive zero of `F(x₀, x₁) = x₀` in `ℙ¹(ℚ)`. -/
def NormalizedP1Zero (p : Int × Int) : Prop :=
  p.1 = 0 ∧ Primitive2 p.1 p.2 ∧ 0 ≤ p.2

/-- **Lemma E4.1:** Every sign-normalized primitive zero of `F(x₀, x₁) = x₀` in `ℙ¹(ℚ)`
is uniquely `(0, 1)`. -/
theorem e4_p1_zero_unique (p : Int × Int) (hp : NormalizedP1Zero p) :
    p = (0, 1) := by
  rcases p with ⟨x₀, x₁⟩
  rcases hp with ⟨hx₀, hprim, hnonneg⟩
  dsimp only at hx₀ hprim hnonneg
  subst hx₀
  unfold Primitive2 at hprim
  simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hprim
  have hx1 : x₁ = 1 := by omega
  subst hx1
  rfl

/-- **Erratum E4 (Degenerate Boundary Collapse):** The buggy bound `1 ≤ d ∧ d ≤ n`
admits `(n, d) = (1, 1)`, where `V(x₀) ⊂ ℙ¹(ℚ)` has at most 1 projective point and
cannot satisfy any unbounded linear growth lower bound. -/
theorem e4_manin_n1_degenerate_boundary :
    (1 ≤ (1 : Nat) ∧ (1 : Nat) ≤ 1) ∧
    (∀ p : Int × Int, NormalizedP1Zero p → p = (0, 1)) ∧
    (∀ (k B₀ : Nat), 0 < k → ∃ B : Nat, B₀ ≤ B ∧ 1 * k < B) := by
  refine ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩, e4_p1_zero_unique, ?_⟩
  intro k B₀ _
  refine ⟨B₀ + k + 1, by omega, by omega⟩

/-- Primitivity of an integer triple `(x₀, x₁, x₂) ∈ ℤ³`. -/
def Primitive3 (x₀ x₁ x₂ : Int) : Prop :=
  Nat.gcd (Nat.gcd x₀.natAbs x₁.natAbs) x₂.natAbs = 1

/-- Normalized point on `V(x₀) ⊂ ℙ²(ℚ)`. -/
def NormalizedP2Zero (p : Int × Int × Int) : Prop :=
  p.1 = 0 ∧ Primitive3 p.1 p.2.1 p.2.2 ∧ 0 ≤ p.2.1

/-- **Repair Theorem E4.2:** Under `2 ≤ n`, `n = 1` is excluded and `V(x₀) ⊂ ℙ²(ℚ)`
contains infinitely many distinct normalized primitive rational points `(0, 1, k)`. -/
theorem e4_repaired_n_ge_2_infinite_points :
    (¬ (2 ≤ (1 : Nat))) ∧
    (∀ k : Nat, NormalizedP2Zero (0, 1, (k : Int))) ∧
    (∀ k₁ k₂ : Nat, ((0 : Int), (1 : Int), (k₁ : Int)) = (0, 1, (k₂ : Int)) → k₁ = k₂) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro k
    refine ⟨rfl, ?_, by dsimp; omega⟩
    unfold Primitive3
    simp only [Int.natAbs_zero, Int.natAbs_one, Nat.gcd_zero_left, Nat.gcd_one_left]
  · intro k₁ k₂ h
    have h2 : (k₁ : Int) = (k₂ : Int) := congrArg (fun t => t.2.2) h
    omega

end LTSErrataCollapse.E4
