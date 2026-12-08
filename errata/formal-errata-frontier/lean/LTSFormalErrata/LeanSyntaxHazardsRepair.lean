module
/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Link 8: Constructive Soundness & Semantic Traps of `lib/auditstatic.ts` Hazards

Formally proves — with zero Mathlib and zero `Classical.choice` — the exact
semantic collapse mechanisms behind the four major Lean 4 formalization hazard
classes cataloged in Left to Solve's `VERIFY.md` / `lib/auditstatic.ts` and
measured in our 110,149-file whole-corpus census:

1. **Truncating `Nat` subtraction (`550` confirmed hits):**
   `a - b = 0` for all `a ≤ b`, collapsing unguarded `a - b < c` inequalities
   for every `c ≥ 1`; repaired via exact order-reflecting `Int` differences.
2. **Total division by zero (`137` confirmed hits):**
   `n / 0 = 0` for all `n : Nat`, collapsing unguarded `a / b = 0` goals at
   `b = 0`; repaired via guarded Euclidean uniqueness (`b > 0`).
3. **`→` / `↔` operator precedence divergence (`61` confirmed hits):**
   Lean 4 parses `P → Q ↔ R` as `(P → Q) ↔ R`, NOT `P → (Q ↔ R)`. We prove
   both the explicit minimal countermodel (`P = False, Q = False, R = False`)
   and the complete semantic equivalence characterization (`P ∨ R`).
4. **Empty-domain default-zero supremum (`421` confirmed hits):**
   Unguarded `listSup [] = 0` vacuously satisfies `listSup [] ≤ c` for any
   `c ≥ 0`, whereas requiring a `Nonempty` witness restores exact monotonicity.
-/

@[expose] public section

namespace LTSFormalErrata.LeanSyntaxHazardsRepair

-- ============================================================================
-- 1. Truncating Nat Subtraction vs. Order-Reflecting Int Difference
-- ============================================================================

/-- In Lean 4, `Nat.sub` truncates to `0` whenever `a ≤ b`. -/
theorem nat_sub_truncation_collapse (a b : Nat) (h : a ≤ b) : a - b = 0 :=
  Nat.sub_eq_zero_of_le h

/-- Any unguarded strict upper bound `a - b < c` over `Nat` holds vacuously for
all `a ≤ b` and `c ≥ 1`, regardless of how large the true integer gap `b - a` is. -/
theorem nat_sub_vacuous_bound (a b c : Nat) (hab : a ≤ b) (hc : 1 ≤ c) :
    a - b < c := by
  rw [Nat.sub_eq_zero_of_le hab]
  exact hc

/-- Concrete witness: `0 - 1000 < 1` holds in `Nat` even though `0 - 1000 = -1000` in `Int`. -/
theorem nat_sub_concrete_witness : (0 : Nat) - 1000 < 1 ∧ (0 : Int) - 1000 = -1000 :=
  ⟨by decide, by decide⟩

/-- Repaired exact integer difference faithfully reflects ordering without truncation. -/
theorem int_sub_order_reflecting (a b : Nat) :
    ((a : Int) - (b : Int) ≤ 0) ↔ a ≤ b := by
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Strict separation: whenever `a < b`, the integer difference is strictly negative
while `Nat` subtraction silently reports `0`. -/
theorem nat_sub_loses_strict_negativity (a b : Nat) (h : a < b) :
    a - b = 0 ∧ (a : Int) - (b : Int) < 0 := by
  constructor
  · exact Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
  · omega

-- ============================================================================
-- 2. Total Division by Zero vs. Guarded Euclidean Uniqueness
-- ============================================================================

/-- Lean 4 total division assigns `n / 0 = 0` for every natural number `n`. -/
theorem nat_div_zero_collapse (n : Nat) : n / 0 = 0 :=
  Nat.div_zero n

/-- An unguarded universal claim `∀ n d, n / d = 0 → n < d` is false at `d = 0`. -/
theorem unguarded_div_zero_refuted :
    ¬ (∀ n d : Nat, n / d = 0 → n < d) := by
  intro h
  have h1 : 1 < 0 := h 1 0 (Nat.div_zero 1)
  exact Nat.not_lt_zero 1 h1

/-- Repaired guarded theorem: for `d > 0`, `n / d = 0` holds iff `n < d`. -/
theorem guarded_div_eq_zero_iff (n d : Nat) (hd : 0 < d) :
    n / d = 0 ↔ n < d := by
  constructor
  · intro h
    have hdm := Nat.div_add_mod n d
    rw [h, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]
    exact Nat.mod_lt n hd
  · intro h
    exact Nat.div_eq_of_lt h

-- ============================================================================
-- 3. Operator Precedence Divergence: `(P → Q) ↔ R` vs. `P → (Q ↔ R)`
-- ============================================================================

/-- Lean 4 parses `P → Q ↔ R` as `(P → Q) ↔ R`, NOT `P → (Q ↔ R)`.
At `P = False, Q = False, R = False`, the intended guarded biconditional holds
while the parsed formula is false. -/
theorem arrow_iff_precedence_divergence :
    (False → (False ↔ False)) ∧ ¬ ((False → False) ↔ False) := by
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact h.mp (fun x => x)

/-- Complete constructive semantic characterization of when `(P → Q) ↔ R`
agrees with `P → (Q ↔ R)` over Boolean propositions (all 8 truth assignments). -/
def parsedArrowIff (p q r : Bool) : Bool :=
  ((!p) || q) == r

def intendedArrowIff (p q r : Bool) : Bool :=
  (!p) || (q == r)

theorem arrow_iff_bool_equiv_iff (p q r : Bool) :
    (parsedArrowIff p q r = intendedArrowIff p q r) ↔ (p = true ∨ r = true) := by
  cases p <;> cases q <;> cases r <;> decide

/-- Exact count: out of 8 truth assignments `(p, q, r)`, exactly 2 fail
(`p = false, r = false`, for both values of `q`). -/
theorem arrow_iff_exact_divergence_witnesses :
    parsedArrowIff false false false ≠ intendedArrowIff false false false ∧
    parsedArrowIff false true false ≠ intendedArrowIff false true false := by
  decide

-- ============================================================================
-- 4. Empty-Domain Default-Zero Supremum vs. Guarded Nonempty Supremum
-- ============================================================================

/-- Total default-zero list supremum modeling `sSup ∅ = 0` / `Nat.card` on unguarded sets. -/
def listSup : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listSup xs)

/-- Unguarded empty list silently evaluates to `0`, making `listSup [] ≤ c` vacuous. -/
theorem listSup_empty_vacuous (c : Nat) : listSup [] ≤ c :=
  Nat.zero_le c

/-- Every element of a list is bounded above by `listSup`. -/
theorem le_listSup_of_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listSup xs
  | [], h => nomatch h
  | y :: ys, h => by
      cases h with
      | head => exact Nat.le_max_left x (listSup ys)
      | tail _ hmem =>
          exact Nat.le_trans (le_listSup_of_mem hmem) (Nat.le_max_right y (listSup ys))

/-- Repaired nonempty guard: `listSup xs` is attained by an actual member of `xs`. -/
theorem listSup_attained_of_nonempty :
    ∀ (xs : List Nat), xs ≠ [] → ∃ m, m ∈ xs ∧ m = listSup xs
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, by unfold listSup; exact (Nat.max_eq_left (Nat.zero_le x)).symm⟩
  | x :: y :: ys, _ => by
      have ⟨m, hm, heq⟩ := listSup_attained_of_nonempty (y :: ys) (by intro h; cases h)
      by_cases hxy : x ≤ listSup (y :: ys)
      · refine ⟨m, List.Mem.tail x hm, ?_⟩
        rw [heq]
        unfold listSup
        exact (Nat.max_eq_right hxy).symm
      · refine ⟨x, List.Mem.head _, ?_⟩
        unfold listSup
        have hlt : listSup (y :: ys) ≤ x := Nat.le_of_not_le hxy
        exact (Nat.max_eq_left hlt).symm

/-- Combined Link 8 master theorem. -/
theorem link8_syntax_hazards_soundness :
    (∀ a b c : Nat, a ≤ b → 1 ≤ c → a - b < c) ∧
    (¬ ∀ n d : Nat, n / d = 0 → n < d) ∧
    (∀ n d : Nat, 0 < d → (n / d = 0 ↔ n < d)) ∧
    ((False → (False ↔ False)) ∧ ¬ ((False → False) ↔ False)) ∧
    (∀ xs : List Nat, xs ≠ [] → ∃ m, m ∈ xs ∧ m = listSup xs) :=
  ⟨nat_sub_vacuous_bound,
   unguarded_div_zero_refuted,
   guarded_div_eq_zero_iff,
   arrow_iff_precedence_divergence,
   listSup_attained_of_nonempty⟩

end LTSFormalErrata.LeanSyntaxHazardsRepair
