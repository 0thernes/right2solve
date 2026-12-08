-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse.FOLanguage

/-!
# Infinite-Family Exact Sharpness of the Ehrenfeucht–Fraïssé `(2^q - 1)` Threshold

In `EhrenfeuchtFraisse.lean` (Theorem B2), we proved that any ordered first-order sentence `φ`
of quantifier rank `q` is invariant across finite block-ordered structures whose color counts
agree up to threshold `T_q = 2^q - 1`.

This zero-Mathlib module proves that `T_q = 2^q - 1` is **exact and
unimprovable by even 1 for every quantifier rank `q ≥ 1`**:
- Using binary-splitting (Savitch-style) de Bruijn formulas `distAtLeast`, `leftAtLeast`,
  `rightAtLeast`, and `hasAtLeastPow2Sub1 q : OrderedSentence 0`, we construct an explicit
  ordered FO sentence of quantifier rank `exactly q` (`hasAtLeastPow2Sub1_qrank`) satisfying:
  ```lean
  OrderedSentence.eval emptyColoring (stdSLO m) (hasAtLeastPow2Sub1 q) ↔ 2 ^ q - 1 ≤ m
  ```
- Consequently (`ef_threshold_sharp`), for EVERY `q ≥ 1`, `hasAtLeastPow2Sub1 q` is FALSE on
  `Fin (2^q - 2)` and TRUE on `Fin (2^q - 1)` — proving `2^q - 1` is sharp across the entire
  infinite hierarchy `q = 1, 2, 3, ...`.
-/

@[expose] public section

namespace LTSErrataCollapse.Sharpness

open LTSErrataCollapse.FO

/-- Constructive conjunction equivalence for `OrderedFormula.and` when both semantic targets
are `Decidable` (avoids `Classical.choice`). -/
private theorem and_eval_iff_dec {c m k : Nat} (L : Coloring c m) (ord : SLO m)
    (ρ : Fin k → Fin m) (φ ψ : OrderedFormula c k) {P Q : Prop} [Decidable P] [Decidable Q]
    (hφ : φ.eval L ord ρ ↔ P) (hψ : ψ.eval L ord ρ ↔ Q) :
    (OrderedFormula.and φ ψ).eval L ord ρ ↔ P ∧ Q := by
  simp only [OrderedFormula.and, OrderedFormula.not, OrderedFormula.eval]
  rw [hφ, hψ]
  constructor
  · intro h
    by_cases hp : P
    · by_cases hq : Q
      · exact ⟨hp, hq⟩
      · exact False.elim (h (fun _ hq' => hq hq'))
    · exact False.elim (h (fun hp' _ => hp hp'))
  · rintro ⟨hp, hq⟩ h
    exact h hp hq

/-- Ordered formula constant `⊤ := ⊥ → ⊥` of quantifier rank 0. -/
def orderedTop {c k : Nat} : OrderedFormula c k :=
  .imp .bot .bot

theorem orderedTop_qrank {c k : Nat} : (orderedTop (c := c) (k := k)).qrank = 0 := rfl

theorem orderedTop_eval {c m k : Nat} (L : Coloring c m) (ord : SLO m) (ρ : Fin k → Fin m) :
    (orderedTop (c := c) (k := k)).eval L ord ρ ↔ True := by
  simp [orderedTop, OrderedFormula.eval]

/-- Lift a de Bruijn variable `x : Fin k` by `+1` across a single existential binder. -/
def shiftVar {k : Nat} (x : Fin k) : Fin (k + 1) :=
  ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩

theorem extendEnv_shiftVar {k m : Nat} (ρ : Fin k → Fin m) (a : Fin m) (x : Fin k) :
    extendEnv ρ a (shiftVar x) = ρ x := rfl

theorem extendEnv_zero {k m : Nat} (ρ : Fin k → Fin m) (a : Fin m) :
    extendEnv ρ a ⟨0, Nat.zero_lt_succ k⟩ = a := rfl

/-- Binary-splitting ordered FO formula `distAtLeast r x y` of quantifier rank `r`, expressing
`ρ x + 2^r ≤ ρ y` in `(Fin m, stdSLO m)`. -/
def distAtLeast : (r : Nat) → {k : Nat} → Fin k → Fin k → OrderedFormula 0 k
  | 0, _, x, y => .lt x y
  | r + 1, k, x, y =>
      let z : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      .ex (OrderedFormula.and (distAtLeast r (shiftVar x) z) (distAtLeast r z (shiftVar y)))

theorem distAtLeast_qrank :
    ∀ (r : Nat) {k : Nat} (x y : Fin k), (distAtLeast r x y).qrank = r
  | 0, _, _, _ => rfl
  | r + 1, _, x, y => by
      simp only [distAtLeast, OrderedFormula.qrank, OrderedFormula.and, OrderedFormula.not]
      rw [distAtLeast_qrank r, distAtLeast_qrank r]
      omega

/-- Exact semantics of `distAtLeast r x y` on `(Fin m, stdSLO m)`:
holds iff `(ρ x).val + 2 ^ r ≤ (ρ y).val`. -/
theorem distAtLeast_eval :
    ∀ (r : Nat) {m k : Nat} (L : Coloring 0 m) (ρ : Fin k → Fin m) (x y : Fin k),
      (distAtLeast r x y).eval L (stdSLO m) ρ ↔ (ρ x).val + 2 ^ r ≤ (ρ y).val
  | 0, m, _, L, ρ, x, y => by
      simp only [distAtLeast, OrderedFormula.eval, stdSLO, decide_eq_true_eq, Nat.pow_zero]
      omega
  | r + 1, m, k, L, ρ, x, y => by
      simp only [distAtLeast, OrderedFormula.eval]
      constructor
      · rintro ⟨a, ha⟩
        have ih1 := distAtLeast_eval r L (extendEnv ρ a) (shiftVar x) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := distAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩ (shiftVar y)
        have hand := (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mp ha
        simp only [extendEnv_shiftVar, extendEnv_zero] at hand
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
          rw [Nat.pow_succ]; omega
        omega
      · intro hle
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
          rw [Nat.pow_succ]; omega
        have haLt : (ρ x).val + 2 ^ r < m := by
          have hy := (ρ y).isLt
          omega
        let a : Fin m := ⟨(ρ x).val + 2 ^ r, haLt⟩
        refine ⟨a, ?_⟩
        have ih1 := distAtLeast_eval r L (extendEnv ρ a) (shiftVar x) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := distAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩ (shiftVar y)
        refine (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mpr ?_
        simp only [extendEnv_shiftVar, extendEnv_zero, a]
        omega

/-- Binary-splitting formula `leftAtLeast r x` of quantifier rank `r`, expressing
`2^r - 1 ≤ (ρ x).val` (at least `2^r - 1` elements strictly before `x`). -/
def leftAtLeast : (r : Nat) → {k : Nat} → Fin k → OrderedFormula 0 k
  | 0, _, _ => orderedTop
  | r + 1, k, x =>
      let z : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      .ex (OrderedFormula.and (leftAtLeast r z) (distAtLeast r z (shiftVar x)))

theorem leftAtLeast_qrank :
    ∀ (r : Nat) {k : Nat} (x : Fin k), (leftAtLeast r x).qrank = r
  | 0, _, _ => rfl
  | r + 1, _, x => by
      simp only [leftAtLeast, OrderedFormula.qrank, OrderedFormula.and, OrderedFormula.not]
      rw [leftAtLeast_qrank r, distAtLeast_qrank r]
      omega

private theorem pow2_pos (r : Nat) : 1 ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem leftAtLeast_eval :
    ∀ (r : Nat) {m k : Nat} (L : Coloring 0 m) (ρ : Fin k → Fin m) (x : Fin k),
      (leftAtLeast r x).eval L (stdSLO m) ρ ↔ 2 ^ r - 1 ≤ (ρ x).val
  | 0, _, _, L, ρ, x => by
      simp [leftAtLeast, orderedTop, OrderedFormula.eval]
  | r + 1, m, k, L, ρ, x => by
      simp only [leftAtLeast, OrderedFormula.eval]
      have hp : 1 ≤ 2 ^ r := pow2_pos r
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      constructor
      · rintro ⟨a, ha⟩
        have ih1 := leftAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := distAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩ (shiftVar x)
        have hand := (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mp ha
        simp only [extendEnv_shiftVar, extendEnv_zero] at hand
        omega
      · intro hle
        have haLt : 2 ^ r - 1 < m := by
          have hx := (ρ x).isLt
          omega
        let a : Fin m := ⟨2 ^ r - 1, haLt⟩
        refine ⟨a, ?_⟩
        have ih1 := leftAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := distAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩ (shiftVar x)
        refine (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mpr ?_
        simp only [extendEnv_shiftVar, extendEnv_zero, a]
        omega

/-- Symmetric binary-splitting formula `rightAtLeast r x` of quantifier rank `r`, expressing
`(ρ x).val + (2^r - 1) < m` (at least `2^r - 1` elements strictly after `x`). -/
def rightAtLeast : (r : Nat) → {k : Nat} → Fin k → OrderedFormula 0 k
  | 0, _, _ => orderedTop
  | r + 1, k, x =>
      let z : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      .ex (OrderedFormula.and (distAtLeast r (shiftVar x) z) (rightAtLeast r z))

theorem rightAtLeast_qrank :
    ∀ (r : Nat) {k : Nat} (x : Fin k), (rightAtLeast r x).qrank = r
  | 0, _, _ => rfl
  | r + 1, _, x => by
      simp only [rightAtLeast, OrderedFormula.qrank, OrderedFormula.and, OrderedFormula.not]
      rw [distAtLeast_qrank r, rightAtLeast_qrank r]
      omega

theorem rightAtLeast_eval :
    ∀ (r : Nat) {m k : Nat} (L : Coloring 0 m) (ρ : Fin k → Fin m) (x : Fin k),
      (rightAtLeast r x).eval L (stdSLO m) ρ ↔ (ρ x).val + (2 ^ r - 1) < m
  | 0, m, _, L, ρ, x => by
      simp only [rightAtLeast, orderedTop, OrderedFormula.eval, Nat.pow_zero, Nat.sub_self, Nat.add_zero]
      exact ⟨fun _ => (ρ x).isLt, fun _ h => h⟩
  | r + 1, m, k, L, ρ, x => by
      simp only [rightAtLeast, OrderedFormula.eval]
      have hp : 1 ≤ 2 ^ r := pow2_pos r
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      constructor
      · rintro ⟨a, ha⟩
        have ih1 := distAtLeast_eval r L (extendEnv ρ a) (shiftVar x) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := rightAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩
        have hand := (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mp ha
        simp only [extendEnv_shiftVar, extendEnv_zero] at hand
        omega
      · intro hlt
        have haLt : (ρ x).val + 2 ^ r < m := by omega
        let a : Fin m := ⟨(ρ x).val + 2 ^ r, haLt⟩
        refine ⟨a, ?_⟩
        have ih1 := distAtLeast_eval r L (extendEnv ρ a) (shiftVar x) ⟨0, Nat.zero_lt_succ k⟩
        have ih2 := rightAtLeast_eval r L (extendEnv ρ a) ⟨0, Nat.zero_lt_succ k⟩
        refine (and_eval_iff_dec L (stdSLO m) (extendEnv ρ a) _ _ ih1 ih2).mpr ?_
        simp only [extendEnv_shiftVar, extendEnv_zero, a]
        omega

/-- Explicit ordered FO sentence `hasAtLeastPow2Sub1 q` of quantifier rank `q` asserting
`2^q - 1 ≤ m` on `(Fin m, stdSLO m)`. -/
def hasAtLeastPow2Sub1 : (q : Nat) → OrderedSentence 0
  | 0 => orderedTop
  | q + 1 =>
      let x : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      .ex (OrderedFormula.and (leftAtLeast q x) (rightAtLeast q x))

/-- Exact quantifier rank: `(hasAtLeastPow2Sub1 q).qrank = q` for every `q : Nat`. -/
theorem hasAtLeastPow2Sub1_qrank : ∀ (q : Nat), (hasAtLeastPow2Sub1 q).qrank = q
  | 0 => rfl
  | q + 1 => by
      simp only [hasAtLeastPow2Sub1, OrderedFormula.qrank, OrderedFormula.and, OrderedFormula.not]
      rw [leftAtLeast_qrank q, rightAtLeast_qrank q]
      omega

/-- Canonical 0-coloring of `Fin m`. -/
def emptyColoring (m : Nat) : Coloring 0 m :=
  fun i => nomatch i

/-- Exact model-theoretic characterization: `hasAtLeastPow2Sub1 q` holds on `(Fin m, stdSLO m)`
if and only if `2^q - 1 ≤ m`. -/
theorem hasAtLeastPow2Sub1_eval (q m : Nat) :
    OrderedSentence.eval (emptyColoring m) (stdSLO m) (hasAtLeastPow2Sub1 q) ↔ 2 ^ q - 1 ≤ m := by
  cases q with
  | zero =>
      simp [hasAtLeastPow2Sub1, OrderedSentence.eval, orderedTop, OrderedFormula.eval]
  | succ r =>
      simp only [hasAtLeastPow2Sub1, OrderedSentence.eval, OrderedFormula.eval]
      have hp : 1 ≤ 2 ^ r := pow2_pos r
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      constructor
      · rintro ⟨a, ha⟩
        have ih1 := leftAtLeast_eval r (emptyColoring m) (extendEnv Fin.elim0 a) ⟨0, Nat.zero_lt_one⟩
        have ih2 := rightAtLeast_eval r (emptyColoring m) (extendEnv Fin.elim0 a) ⟨0, Nat.zero_lt_one⟩
        have hand := (and_eval_iff_dec (emptyColoring m) (stdSLO m) (extendEnv Fin.elim0 a) _ _ ih1 ih2).mp ha
        simp only [extendEnv_zero] at hand
        omega
      · intro hle
        have haLt : 2 ^ r - 1 < m := by omega
        let a : Fin m := ⟨2 ^ r - 1, haLt⟩
        refine ⟨a, ?_⟩
        have ih1 := leftAtLeast_eval r (emptyColoring m) (extendEnv Fin.elim0 a) ⟨0, Nat.zero_lt_one⟩
        have ih2 := rightAtLeast_eval r (emptyColoring m) (extendEnv Fin.elim0 a) ⟨0, Nat.zero_lt_one⟩
        refine (and_eval_iff_dec (emptyColoring m) (stdSLO m) (extendEnv Fin.elim0 a) _ _ ih1 ih2).mpr ?_
        simp only [extendEnv_zero, a]
        omega

/-- **Theorem B5 (Infinite-Family Exact Sharpness of `(2^q - 1)` Threshold):**
For EVERY quantifier rank `q ≥ 1`, there exists an explicit ordered FO sentence `ψ` of
quantifier rank `q` that is FALSE on `Fin (2^q - 2)` and TRUE on `Fin (2^q - 1)`.
Proves that the Ehrenfeucht–Fraïssé threshold `T_q = 2^q - 1` of Theorem B2 is unimprovable
by even `1` for every `q ≥ 1`. Zero Mathlib. -/
theorem ef_threshold_sharp (q : Nat) (hq : 1 ≤ q) :
    ∃ ψ : OrderedSentence 0,
      ψ.qrank = q ∧
      ¬ OrderedSentence.eval (emptyColoring (2 ^ q - 2)) (stdSLO (2 ^ q - 2)) ψ ∧
      OrderedSentence.eval (emptyColoring (2 ^ q - 1)) (stdSLO (2 ^ q - 1)) ψ := by
  refine ⟨hasAtLeastPow2Sub1 q, hasAtLeastPow2Sub1_qrank q, ?_, ?_⟩
  · rw [hasAtLeastPow2Sub1_eval]
    have hp : 2 ≤ 2 ^ q := by
      cases q with
      | zero => omega
      | succ r =>
          have h1 := pow2_pos r
          rw [Nat.pow_succ]; omega
    omega
  · rw [hasAtLeastPow2Sub1_eval]
    exact Nat.le_refl _

end LTSErrataCollapse.Sharpness
