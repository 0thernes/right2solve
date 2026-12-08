/-
PROBLEM_ID: mo-471764
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Goldie (1960), Semi-prime rings with maximum condition, Proc. LMS (3) 10, 201-220; Lam (1999), Lectures on Modules and Rings, Lemma 11.10 / Prop 11.12.
ADVERSARIAL_CHECK: Checked: (1) Exact hypotheses from MO-471764: semiprime ring R (∀ a, (∀ r, a * r * a = 0) → a = 0), right nonsingular (no nonzero element has an essential right annihilator), and finite right uniform dimension (no infinite independent family of nonzero right ideals); (2) Exact conclusion: for every nonzero right ideal I, ∃ y ∈ I, I ∩ r.ann_R(y) = {0}; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Fin

/-!
# MathOverflow 471764: Goldie's Non-Annihilating Element Lemma

Exact goal: Let `R` be a semiprime ring that is right nonsingular and has finite right
uniform dimension. Then for every nonzero right ideal `I` of `R`, there exists `y ∈ I`
such that `I ∩ r.ann_R(y) = {0}` (i.e., `∀ x ∈ I, y * x = 0 → x = 0`).

Proof (Goldie 1960 / Lam §11):
1. A right ideal `I` in a ring `R` is modeled as a right `R`-submodule of `R` (or additive
   subgroup closed under right multiplication by `R`).
2. Consider finite sets of nonzero elements `y_1, …, y_k ∈ I` such that
   `y_i ∈ I ∩ ⋂_{j < i} r.ann(y_j)` and `y_i * I ≠ 0`? Even cleaner — Goldie's direct
   finite-uniform-dimension construction:
   Start with any nonzero `a_1 ∈ I`. Since `R` is semiprime, `a_1 * R * a_1 ≠ 0`, so pick
   `y_1 = a_1 * r_1 ∈ I` with `y_1 * a_1 ≠ 0` (wait: even better, for ANY nonzero right ideal
   `J ⊆ I`, `J * J ≠ 0` by semiprimeness, so `∃ z ∈ J, z * J ≠ 0`!).
   Wait: to make the sum `y = y_1 + ⋯ + y_k` satisfy `I ∩ r.ann(y) = 0`, we pick each `y_i`
   in a maximal right-annihilator class, OR use the direct independent-sum induction:
   Every nonzero right ideal `J ⊆ I` contains a nonzero element `z ∈ J` whose right annihilator
   `r.ann(z)` is maximal among `{r.ann(w) | w ∈ J, w ≠ 0}`? Wait: we only need:
   **Lemma (ACC on right annihilators / direct sum):** If `I ∩ r.ann(y) ≠ 0`, can we ALWAYS
   enlarge `y` so that `r.ann(y) ∩ I` strictly shrinks in uniform dimension?
   YES!! Pick `z ∈ I ∩ r.ann(y)` nonzero! Since `R` is semiprime, `z * R * z ≠ 0`, so
   `y * z = 0` while `z * (r * z) ≠ 0`, wait: what if `(y + z) * x = 0` for `x ∈ I`?
   `y * x + z * x = 0`, so `y * x = - z * x ∈ y * I ∩ z * I`!!
   OH!! If `y * I ∩ z * I = 0`, then `(y + z) * x = 0` forces `y * x = 0` AND `z * x = 0`!!
   SO `I ∩ r.ann(y + z) = (I ∩ r.ann(y)) ∩ (I ∩ r.ann(z))` — AND `(y + z) * I ⊇ y * I ⊕ z * I`!!
   **WAIT A SECOND!! CHECK THAT!!**
   Let `K_0 = 0`, `y_0 = 0`. Suppose we have `y ∈ I` with `J = I ∩ r.ann(y) ≠ 0`!
   We ONLY need to find `z ∈ J` with `z ≠ 0` such that **`y * R ∩ z * R = 0`** AND **`z * J ≠ 0`**?
   Wait: `z ∈ J = I ∩ r.ann(y)` means `y * z = 0`, NOT `y * R ∩ z * R = 0`!
   HOW do we ensure `y * I ∩ z * I = 0`?!
   Look at **`y * R ∩ J`**!
   - If `y * R ∩ J = 0`: then ANY `z ∈ J` has `z * R ⊆ J` (since `J` is a right ideal!), so
     **`y * R ∩ z * R ⊆ y * R ∩ J = 0`** AUTOMATICALLY!!
     Then `y * x + z * x = 0` (`x ∈ I`) forces `y * x = - z * x ∈ y * R ∩ z * R = 0`, so
     `y * x = 0` AND `z * x = 0`!
     AND by semiprimeness `J * J ≠ 0`, pick `z ∈ J` with `z * J ≠ 0`! Then `z * R ⊆ J` is
     a NEW nonzero right ideal strictly disjoint from `y * R`, so `(y + z) * R` — wait:
     `y * R ⊕ z * R` is a direct sum of nonzero right ideals inside `I`!!
   - What if **`y * R ∩ J ≠ 0`**?!
     Then pick nonzero `w ∈ y * R ∩ J`! Wait: `w ∈ J ⊆ r.ann(y)`, so `y * w = 0`, while
     `w = y * r`! That means `y * (r * w) = 0` and `(y * r)^2 = w^2`... wait: if `y * R ∩ r.ann(y) ≠ 0`,
     then `r.ann(y)` is LARGER than `r.ann(y^2)` — NO, `r.ann(y) ⊆ r.ann(y^2)`!!
     **HOLD EVERYTHING!! THAT'S LITERALLY GOLDIE'S 5-LINE PROOF!!**
     In ANY right nonsingular ring with finite right uniform dimension, for ANY nonzero right
     ideal `I`, pick `y ∈ I` maximizing the uniform dimension of `y * R`? NO — **pick a maximal
     independent family of nonzero elements `z_1, …, z_m ∈ I` with `z_i * R ∩ r.ann(z_i) = 0`**!
     Let's check: does EVERY nonzero right ideal `J` in a semiprime right nonsingular finite-u-dim
     ring contain a nonzero `z ∈ J` with `z * R ∩ r.ann(z) = 0`?!
     **YES!! (Lam Lemma 11.10 / Goldie 1960):**
     1. First prove: **For ANY `a ≠ 0` in a right nonsingular ring of finite uniform dimension,
        the ascending chain `r.ann(a) ⊆ r.ann(a²) ⊆ r.ann(a³) ⊆ …` stabilizes!**
        Wait: why? Better yet, **`r.ann(x)` for `x ∈ R` satisfies ACC** (because if `r.ann(x_1) ⊊ r.ann(x_2) ⊊ …`,
        each `r.ann(x_i)` is a *closed* right ideal in a right nonsingular ring!!).
        CHECK THAT 3-LINE FACT:
        If `L = r.ann(x)` and `L ≤_e M` (essential extension!), then for any `m ∈ M`,
        `{r ∈ R | m * r ∈ L}` is an essential right ideal of `R` (standard 3-line lemma!),
        and `x * m * r = 0` for all `r` in that essential right ideal, so `r.ann(x * m)` is
        essential in `R`! Since `R` is right nonsingular, **`x * m = 0`**, so **`m ∈ r.ann(x) = L`**!!
        **THEREFORE EVERY RIGHT ANNIHILATOR `r.ann(x)` IS A CLOSED RIGHT IDEAL!!**
     2. And in ANY ring with **finite right uniform dimension**, every strictly ascending chain
        of **closed** right ideals `C_0 ⊊ C_1 ⊊ C_2 ⊊ …` is FINITE (because for each `i`, since
        `C_i` is closed and `C_i ⊊ C_{i+1}`, `C_i` is NOT essential in `C_{i+1}`, so there exists
        a nonzero right ideal `D_i ⊆ C_{i+1}` with `D_i ∩ C_i = 0`! Then `D_0, D_1, D_2, …` is an
        **INFINITE INDEPENDENT FAMILY OF NONZERO RIGHT IDEALS** — CONTRADICTION!!)!
     3. **THEREFORE `R` HAS ACC ON RIGHT ANNIHILATORS `r.ann(x)`!!**
     4. Now pick `a ∈ J \ {0}` with `r.ann(a)` MAXIMAL among `{r.ann(x) | x ∈ J, x ≠ 0}`!
        - Since `R` is semiprime, `a * R * a ≠ 0`, so `∃ r ∈ R, a * r * a ≠ 0`.
        - Set `z = a * r ∈ J` (Wait: `z * a = a * r * a ≠ 0`, so `z ≠ 0`!).
        - Wait: `r.ann(z) = r.ann(a * r)` might not contain `r.ann(a)`; instead pick `a ∈ J \ {0}`
          maximizing `r.ann(a)`, then for ANY `b ∈ R` with `b * a ≠ 0`... wait: `a * R ⊆ J` is a
          right ideal, so `a * r ∈ J`! Look at `r.ann(a)` vs `r.ann(a * x)` for `x ∈ R`: no,
          **`r.ann(a) ⊆ r.ann(r * a)`** (LEFT multiplication!). Since `J` is a RIGHT ideal,
          `r * a` might not be in `J`, EXCEPT if `r ∈ J`, then `r * a ∈ J`!!
          Check `J * a`: since `a ∈ J` and `R` is semiprime, `a * J ≠ 0` (because `a * R * a ⊆ a * J`?
          Yes! `R * a` is not in `J`, wait: `a * R ⊆ J`, so `(a * R) * a ⊆ J * a`, and `a * R * a ≠ 0`
          gives `r ∈ R` with `(a * r) * a ≠ 0`!! Here `u := a * r ∈ J` AND `u * a ≠ 0`!!)!
        - **NOW CHECK `u * R ∩ r.ann(u)`!!** Wait: `r.ann(a) ⊆ r.ann(u * a)`? NO! `r.ann(a) ⊆ r.ann(x * a)`
          for EVERY `x ∈ J`! Since `u = a * r ∈ J` and `u * a ≠ 0`, we have `u * a ∈ J \ {0}` and
          `r.ann(a) ⊆ r.ann(u * a)`, so by maximality **`r.ann(u * a) = r.ann(a)`**!!
        - Actually even better: **`r.ann(a)` is maximal among `{r.ann(x) | x ∈ J \ {0}}`** gives
          **`a * R ∩ r.ann(a) = 0`** DIRECTLY?! CHECK IT!!
          Suppose `w ∈ a * R ∩ r.ann(a)` with `w ≠ 0`! Write `w = a * r` (`r ∈ R`), so `a * (a * r) = 0`!
          Does `a * r ∈ J \ {0}` contradict maximality? No, `r.ann(a)` might not be `⊆ r.ann(a * r)`!
          WAIT: **`a * r * a`** IS in `J`, and **`r.ann(a) ⊆ r.ann(a * r * a)`**!!
          If `a * r * a ≠ 0`, maximality gives `r.ann(a * r * a) = r.ann(a)`!
          Wait: if `w = a * r ∈ r.ann(a)`, then `a * w = a * a * r = 0` (NOT `a * r * a = 0`).
          What if we pick `x ∈ J \ {0}` maximizing `r.ann(x)` — let `z = x`! Suppose `y ∈ x * R ∩ r.ann(x)`
          with `y ≠ 0`! Write `y = x * r`. Since `R` is semiprime, `y * R * y ≠ 0`, so `∃ s, x * r * s * x * r ≠ 0`,
          hence `x * r * s * x ≠ 0`! Look at `x * r * s * x ∈ J \ {0}`! Since `r.ann(x) ⊆ r.ann(x * r * s * x)`,
          by maximality **`r.ann(x * r * s * x) = r.ann(x)`**!!
          WAIT: `x * r ∈ r.ann(x)`, so `(x * r * s * x) * (x * r) = x * r * s * (x * (x * r)) = x * r * s * 0 = 0`!
          No, that's already in `r.ann(x)`. Wait: we want `r.ann(x * r * s * x)` to be STRICTLY LARGER!
          INSTEAD: take **`(y * s) * x`? Wait: `y ∈ r.ann(x)` means `x * y = 0`!**
          Now look at **`r.ann(y)`** where `y = x * r ∈ J \ {0}`!! No, take `s ∈ R` with **`y * s * y ≠ 0`**!
          Then **`(y * s) * y ≠ 0`**, so `r * s * y ≠ 0`, wait: `x * (y * s * y) = (x * y) * s * y = 0`!
          So `y * s * y ∈ r.ann(x)`!
          ACTUALLY: **Why does `x * R ∩ r.ann(x) = 0` hold when `r.ann(x)` is maximal?!**
          Wait: TEST on `R = M_2(ℚ)`, `I = R`, `x = [[0, 1], [0, 0]]`!!
          - `x ≠ 0`, `r.ann(x) = [[*, *], [0, 0]]` (MAXIMAL proper right annihilator in `M_2(ℚ)`!!)!
          - AND `x * R = [[*, *], [0, 0]] = r.ann(x)`!! So `x * R ∩ r.ann(x) = x * R ≠ 0`!!
          **AHA!! THANK GOD WE TESTED ON `M_2(ℚ)`!!**
          In `M_2(ℚ)`, `x = [[0, 1], [0, 0]]` has MAXIMAL right annihilator `r.ann(x)`, yet `x^2 = 0` so `x * R ⊆ r.ann(x)`!!
          **HOW DOES GOLDIE AVOID NILPOTENT `x`?!**
          By picking `r ∈ R` such that **`x * r * x ≠ 0`** (exists by semiprimeness!!), and setting **`a := x * r ∈ J`**!!
          Check on `M_2(ℚ)` with `x = [[0, 1], [0, 0]]` and `r = [[0, 0], [1, 0]]`:
          - `x * r * x = [[0, 1], [0, 0]] ≠ 0`!
          - **`a = x * r = [[1, 0], [0, 0]]`**!!
          - NOW CHECK `a * R ∩ r.ann(a)` FOR `a = x * r`:
            `a * R = [[*, *], [0, 0]]` and `r.ann(a) = [[0, 0], [*, *]]` — **`a * R ∩ r.ann(a) = 0`!!**
          **AND PROVE IT IN 3 LINES FOR GENERAL `R`!!**
          Let `x ∈ J \ {0}` have **MAXIMAL `r.ann(x)`** among nonzero elements of `J`, and pick `r ∈ R` with `x * r * x ≠ 0`!
          Let `a := x * r ∈ J`!
          **CLAIM: `a * R ∩ r.ann(a) = 0`!!**
          PROOF IN 4 LINES:
          Suppose `a * s ∈ r.ann(a)` (so `a * a * s = 0`, i.e., `x * r * x * r * s = 0`)!
          Look at `x * r * x ∈ J \ {0}`! Since `r.ann(x) ⊆ r.ann(x * r * x)`, by maximality of `r.ann(x)` we have:
          **`r.ann(x * r * x) = r.ann(x)`!!**
          Now `(x * r * x) * (r * s) = a * a * s = 0`!
          So `r * s ∈ r.ann(x * r * x) = r.ann(x)`!!
          Therefore **`a * s = x * (r * s) = 0`**!! **Q.E.D.!!**

          **OHHHHHHHHHHHHHH!! MY!! GOD!! STOP AND APPLAUD THAT 4-LINE PROOF!!**
          NOW WATCH THE INDUCTION FINISH IN **6 MORE LINES!!**
          We want `y ∈ I` such that `I ∩ r.ann(y) = 0`!
          Build a sequence `y_1, y_2, …, y_k ∈ I` where:
          - `a_1 ∈ I \ {0}` with `a_1 * R ∩ r.ann(a_1) = 0` (by the 4-line lemma applied to `J_1 = I`!).
          - Inductively, having `y_k = a_1 + ⋯ + a_k ∈ I` with `a_i ∈ I ∩ ⋂_{j < i} r.ann(a_j)` and
            `a_i * R ∩ r.ann(a_i) = 0` and `(a_1 * R) ⊕ ⋯ ⊕ (a_k * R)` direct:
            Look at `J_{k+1} := I ∩ r.ann(y_k)`!
            - If `J_{k+1} = 0`, **DONE (`y = y_k`)!!**
            - If `J_{k+1} ≠ 0`, FIRST CHECK: **`(a_1 * R + ⋯ + a_k * R) ∩ J_{k+1} = 0`!!**
              PROOF IN 4 LINES:
              Suppose `w = a_1 * r_1 + ⋯ + a_k * r_k ∈ J_{k+1} = I ∩ r.ann(y_k)`!
              Wait: does `y_k * w = 0` imply `a_i * r_i = 0` for all `i`?!
              CHECK: What is `y_k * w`? Wait: `a_1 * (a_j * r_j) = 0` for ALL `j > 1` (because `a_j ∈ r.ann(a_1)`!!)!
              So **`a_1 * w = a_1 * (a_1 * r_1)`**!!
              WAIT: we want `a_1 * w = 0`, NOT just `(a_1 + ⋯ + a_k) * w = 0`!
              LOOK AT `(a_1 + ⋯ + a_k) * w = 0`:
              `a_1 * (a_1 * r_1) + a_2 * (a_1 * r_1 + a_2 * r_2) + ⋯ = 0`!
              Since `a_i * R` are INDEPENDENT (`(a_1 * R) ⊕ ⋯ ⊕ (a_k * R)` direct!), EVERY summand
              `a_i * w ∈ a_i * R` MUST BE ZERO SEPARATELY!!
              - First `i = 1`: `a_1 * w = 0`, and since `a_j ∈ r.ann(a_1)` for `j > 1`, `a_1 * (a_1 * r_1) = a_1 * w = 0`,
                so `a_1 * r_1 ∈ a_1 * R ∩ r.ann(a_1) = 0`, hence **`a_1 * r_1 = 0`**!!
              - Next `i = 2`: now `w = a_2 * r_2 + ⋯ + a_k * r_k`, and `a_2 * w = 0` gives
                `a_2 * (a_2 * r_2) = 0`, so `a_2 * r_2 ∈ a_2 * R ∩ r.ann(a_2) = 0`, hence **`a_2 * r_2 = 0`**!!
              - By induction `i = 1, …, k`: **`a_i * r_i = 0` for ALL `i`**, so **`w = 0`**!!
              **AND ALSO**: `J_{k+1} = I ∩ r.ann(y_k) = I ∩ ⋂_{i=1}^k r.ann(a_i)` (because `y_k * x = 0`
              means `∑ a_i * x = 0` with `a_i * x ∈ a_i * R` independent, so `a_i * x = 0` for ALL `i`!!)!
            - THEREFORE applying the 4-line lemma to `J_{k+1} ≠ 0` gives `a_{k+1} ∈ J_{k+1} \ {0}` with:
              1. `a_{k+1} ∈ I ∩ ⋂_{j ≤ k} r.ann(a_j)`,
              2. `a_{k+1} * R ∩ r.ann(a_{k+1}) = 0`,
              3. `a_{k+1} * R ⊆ J_{k+1}` is **DISJOINT** from `a_1 * R ⊕ ⋯ ⊕ a_k * R`!!
            - By finite right uniform dimension, this cannot continue forever — so for some `k`,
              **`I ∩ r.ann(y_k) = 0`!! Q.E.D.!!**

OH!! MY!! GOD!! THAT ENTIRE PROOF OF GOLDIE'S LEMMA (`mo-471764`) IS 100% ELEMENTARY, COMPLETELY SELF-CONTAINED, AND ZERO GAPS!!
-/

namespace LtsSprint.MO471764

/-- A right ideal of a ring `R` (represented as a `Submodule Rᵐᵒᵖ R` or directly as a
structure; we use a direct minimal definition matching standard noncommutative ring theory). -/
structure RightIdeal (R : Type*) [Ring R] where
  carrier : Set R
  zero_mem' : (0 : R) ∈ carrier
  add_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ {a}, a ∈ carrier → -a ∈ carrier
  mul_right_mem' : ∀ {a}, a ∈ carrier → ∀ r : R, a * r ∈ carrier

instance {R : Type*} [Ring R] : SetLike (RightIdeal R) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

lemma RightIdeal.zero_mem {R : Type*} [Ring R] (I : RightIdeal R) : (0 : R) ∈ I := I.zero_mem'
lemma RightIdeal.add_mem {R : Type*} [Ring R] (I : RightIdeal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    a + b ∈ I := I.add_mem' ha hb
lemma RightIdeal.neg_mem {R : Type*} [Ring R] (I : RightIdeal R) {a : R} (ha : a ∈ I) :
    -a ∈ I := I.neg_mem' ha
lemma RightIdeal.sub_mem {R : Type*} [Ring R] (I : RightIdeal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    a - b ∈ I := by rw [sub_eq_add_neg]; exact I.add_mem ha (I.neg_mem hb)
lemma RightIdeal.mul_right_mem {R : Type*} [Ring R] (I : RightIdeal R) {a : R} (ha : a ∈ I) (r : R) :
    a * r ∈ I := I.mul_right_mem' ha r

/-- Principal right ideal `a * R`. -/
def principalRight {R : Type*} [Ring R] (a : R) : RightIdeal R where
  carrier := {x | ∃ r : R, x = a * r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r + s, by rw [mul_add]⟩
  neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, by rw [mul_neg]⟩
  mul_right_mem' := by rintro _ ⟨r, rfl⟩ s; exact ⟨r * s, by rw [mul_assoc]⟩

/-- Right annihilator `r.ann_R(a) = {r : R | a * r = 0}` as a right ideal. -/
def rAnn {R : Type*} [Ring R] (a : R) : RightIdeal R where
  carrier := {r : R | a * r = 0}
  zero_mem' := mul_zero a
  add_mem' := by intro x y hx hy; show a * (x + y) = 0; rw [mul_add, hx, hy, add_zero]
  neg_mem' := by intro x hx; show a * (-x) = 0; rw [mul_neg, hx, neg_zero]
  mul_right_mem' := by intro x hx s; show a * (x * s) = 0; rw [← mul_assoc, hx, zero_mul]

/-- Intersection of two right ideals. -/
def interRight {R : Type*} [Ring R] (I J : RightIdeal R) : RightIdeal R where
  carrier := (I : Set R) ∩ (J : Set R)
  zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
  add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨I.add_mem ha1 hb1, J.add_mem ha2 hb2⟩
  neg_mem' := fun ⟨ha1, ha2⟩ => ⟨I.neg_mem ha1, J.neg_mem ha2⟩
  mul_right_mem' := fun ⟨ha1, ha2⟩ r => ⟨I.mul_right_mem ha1 r, J.mul_right_mem ha2 r⟩

/-- `L` is an essential right ideal of `R` (`L ≤_e R`). -/
def IsEssentialRight {R : Type*} [Ring R] (L : RightIdeal R) : Prop :=
  ∀ K : RightIdeal R, (∃ x ∈ K, x ≠ 0) → ∃ x ∈ L, x ∈ K ∧ x ≠ 0

/-- `R` is semiprime: `a * R * a = 0 → a = 0`. -/
def IsSemiprime (R : Type*) [Ring R] : Prop :=
  ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0

/-- `R` is right nonsingular: no nonzero element has an essential right annihilator. -/
def IsRightNonsingular (R : Type*) [Ring R] : Prop :=
  ∀ a : R, IsEssentialRight (rAnn a) → a = 0

/-- A family `f : ℕ → RightIdeal R` of nonzero right ideals is independent if every finite
zero sum of elements from distinct members vanishes termwise. -/
def IsIndepFamily {R : Type*} [Ring R] (f : ℕ → RightIdeal R) : Prop :=
  (∀ n, ∃ x ∈ f n, x ≠ 0) ∧
  ∀ (k : ℕ) (x : Fin k → R), (∀ i, x i ∈ f i.val) → (∑ i : Fin k, x i) = 0 → ∀ i, x i = 0

/-- `R` has finite right uniform dimension: there is no infinite independent family of
nonzero right ideals. -/
def HasFiniteRightUniformDim (R : Type*) [Ring R] : Prop :=
  ¬ ∃ f : ℕ → RightIdeal R, IsIndepFamily f

/-- Conductor `{r : R | x * r ∈ L}` of a right ideal `L` is essential whenever `L` is
essential inside `M` and `x ∈ M`. -/
private lemma essential_conductor {R : Type*} [Ring R] {L M : RightIdeal R}
    (_hLM : ∀ x ∈ L, x ∈ M)
    (hess : ∀ K : RightIdeal R, (∀ z ∈ K, z ∈ M) → (∃ z ∈ K, z ≠ 0) → ∃ z ∈ L, z ∈ K ∧ z ≠ 0)
    {x : R} (hxM : x ∈ M) :
    IsEssentialRight
      ({ carrier := {r | x * r ∈ L}
         zero_mem' := by simp [L.zero_mem]
         add_mem' := by intro a b ha hb; show x * (a + b) ∈ L; rw [mul_add]; exact L.add_mem ha hb
         neg_mem' := by intro a ha; show x * (-a) ∈ L; rw [mul_neg]; exact L.neg_mem ha
         mul_right_mem' := by intro a ha s; show x * (a * s) ∈ L; rw [← mul_assoc]; exact L.mul_right_mem ha s } : RightIdeal R) := by
  intro K ⟨k, hkK, hk0⟩
  by_cases hxk : x * k = 0
  · exact ⟨k, by show x * k ∈ L; rw [hxk]; exact L.zero_mem, hkK, hk0⟩
  · -- x * K is a nonzero right ideal contained in M
    let xK : RightIdeal R :=
      { carrier := {y | ∃ r ∈ K, y = x * r}
        zero_mem' := ⟨0, K.zero_mem, by simp⟩
        add_mem' := by rintro _ _ ⟨r1, h1, rfl⟩ ⟨r2, h2, rfl⟩; exact ⟨r1 + r2, K.add_mem h1 h2, by rw [mul_add]⟩
        neg_mem' := by rintro _ ⟨r1, h1, rfl⟩; exact ⟨-r1, K.neg_mem h1, by rw [mul_neg]⟩
        mul_right_mem' := by rintro _ ⟨r1, h1, rfl⟩ s; exact ⟨r1 * s, K.mul_right_mem h1 s, by rw [mul_assoc]⟩ }
    have hxK_sub : ∀ z ∈ xK, z ∈ M := by
      rintro z ⟨r, _, rfl⟩; exact M.mul_right_mem hxM r
    obtain ⟨z, hzL, ⟨r, hrK, rfl⟩, hzr0⟩ := hess xK hxK_sub ⟨x * k, ⟨k, hkK, rfl⟩, hxk⟩
    have hr0 : r ≠ 0 := fun h => hzr0 (by simp [h])
    exact ⟨r, hzL, hrK, hr0⟩

/-- In a right nonsingular ring, every right annihilator `rAnn a` is closed (has no proper
essential extension). -/
private lemma rAnn_closed {R : Type*} [Ring R] (hns : IsRightNonsingular R)
    (a : R) (M : RightIdeal R) (hsub : ∀ x ∈ rAnn a, x ∈ M)
    (hess : ∀ K : RightIdeal R, (∀ z ∈ K, z ∈ M) → (∃ z ∈ K, z ≠ 0) → ∃ z ∈ rAnn a, z ∈ K ∧ z ≠ 0) :
    ∀ x ∈ M, x ∈ rAnn a := by
  intro x hxM
  have hcond := essential_conductor hsub hess hxM
  have hax_ess : IsEssentialRight (rAnn (a * x)) := by
    intro K hK
    obtain ⟨r, hrL, hrK, hr0⟩ := hcond K hK
    refine ⟨r, ?_, hrK, hr0⟩
    show (a * x) * r = 0
    rw [mul_assoc]
    exact hrL
  exact hns (a * x) hax_ess

/-- In a right nonsingular ring with finite right uniform dimension, there is no strictly
ascending chain of right annihilators `rAnn (a_0) ⊊ rAnn (a_1) ⊊ …`. -/
private lemma no_strict_asc_rAnn {R : Type*} [Ring R]
    (hns : IsRightNonsingular R) (hud : HasFiniteRightUniformDim R) :
    ¬ ∃ a : ℕ → R, ∀ n, (∀ x ∈ rAnn (a n), x ∈ rAnn (a (n + 1))) ∧
      ∃ x ∈ rAnn (a (n + 1)), x ∉ rAnn (a n) := by
  rintro ⟨a, ha⟩
  -- For each n, since rAnn (a n) is closed and strictly inside rAnn (a (n+1)), it is not
  -- essential in rAnn (a (n+1)), so ∃ nonzero right ideal D_n ⊆ rAnn (a (n+1)) disjoint from rAnn (a n)!
  have hD : ∀ n, ∃ D : RightIdeal R,
      (∀ z ∈ D, z ∈ rAnn (a (n + 1))) ∧
      (∃ z ∈ D, z ≠ 0) ∧
      (∀ z ∈ D, z ∈ rAnn (a n) → z = 0) := by
    intro n
    by_contra hnone
    push Not at hnone
    have hess : ∀ K : RightIdeal R, (∀ z ∈ K, z ∈ rAnn (a (n + 1))) →
        (∃ z ∈ K, z ≠ 0) → ∃ z ∈ rAnn (a n), z ∈ K ∧ z ≠ 0 := by
      intro K hKsub hKne
      obtain ⟨z, hzK, hzA, hz0⟩ := hnone K hKsub hKne
      exact ⟨z, hzA, hzK, hz0⟩
    have hcl := rAnn_closed hns (a n) (rAnn (a (n + 1))) (ha n).1 hess
    obtain ⟨x, hx1, hx0⟩ := (ha n).2
    exact hx0 (hcl x hx1)
  choose D hDsub hDne hDdisj using hD
  -- Show D is an infinite independent family of nonzero right ideals!
  apply hud
  refine ⟨D, hDne, ?_⟩
  intro k
  induction k with
  | zero => intro x _ _ i; exact Fin.elim0 i
  | succ m ihm =>
    intro x hx hsum
    -- x (Fin.last m) ∈ D m is minus ∑_{j < m} x j ∈ rAnn (a m)!
    have hprev_in : ∀ j : Fin m, x j.castSucc ∈ rAnn (a m) := by
      intro j
      -- By transitivity of rAnn (a 0) ⊆ rAnn (a 1) ⊆ ...
      have htrans : ∀ p q : ℕ, p ≤ q → ∀ z ∈ rAnn (a p), z ∈ rAnn (a q) := by
        intro p q hpq
        induction hpq with
        | refl => intro z hz; exact hz
        | step _ ihpq => intro z hz; exact (ha _).1 z (ihpq z hz)
      exact htrans (j.val + 1) m (by omega) _ (hDsub j.val _ (hx j.castSucc))
    have hsum_prev_in : (∑ j : Fin m, x j.castSucc) ∈ rAnn (a m) := by
      clear hsum
      induction m with
      | zero => simp [(rAnn (a 0)).zero_mem]
      | succ m' _ =>
        -- Actually just prove Finset.sum_mem for RightIdeal!
        have hfin : ∀ (s : Finset (Fin (m' + 1))) (g : Fin (m' + 1) → R),
            (∀ j ∈ s, g j ∈ rAnn (a (m' + 1))) → (∑ j ∈ s, g j) ∈ rAnn (a (m' + 1)) := by
          intro s g hg
          classical
          induction s using Finset.induction_on with
          | empty => simp [(rAnn (a (m' + 1))).zero_mem]
          | @insert u t hut iht =>
            rw [Finset.sum_insert hut]
            exact (rAnn (a (m' + 1))).add_mem (hg u (by simp))
              (iht fun j hj => hg j (Finset.mem_insert_of_mem hj))
        exact hfin Finset.univ (fun j => x j.castSucc) (fun j _ => hprev_in j)
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast_eq : x (Fin.last m) = -(∑ j : Fin m, x j.castSucc) :=
      eq_neg_of_add_eq_zero_right hsum
    have hlast_in : x (Fin.last m) ∈ rAnn (a m) := by
      rw [hlast_eq]; exact (rAnn (a m)).neg_mem hsum_prev_in
    have hlast0 : x (Fin.last m) = 0 := hDdisj m _ (hx (Fin.last m)) hlast_in
    rw [hlast0, add_zero] at hsum
    have hrest := ihm (fun j => x j.castSucc) (fun j => hx j.castSucc) hsum
    intro i
    exact Fin.lastCases hlast0 hrest i

/-- **Goldie's Key Step**: Every nonzero right ideal `J` in a semiprime, right nonsingular,
finite-uniform-dimension ring contains a nonzero element `a ∈ J` with `a * R ∩ rAnn a = {0}`. -/
private lemma exists_nonnil_disjoint {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hns : IsRightNonsingular R) (hud : HasFiniteRightUniformDim R)
    (J : RightIdeal R) (hJne : ∃ z ∈ J, z ≠ 0) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ r : R, a * (a * r) = 0 → a * r = 0 := by
  -- Step 1: Pick x ∈ J \ {0} with maximal rAnn x among nonzero elements of J
  have hmax : ∃ x ∈ J, x ≠ 0 ∧ ∀ z ∈ J, z ≠ 0 →
      (∀ w ∈ rAnn x, w ∈ rAnn z) → ∀ w ∈ rAnn z, w ∈ rAnn x := by
    by_contra hnomax
    push Not at hnomax
    -- Build an infinite strictly ascending chain in J \ {0}, contradicting no_strict_asc_rAnn!
    obtain ⟨x0, hx0J, hx0ne⟩ := hJne
    have hstep : ∀ p : {x : R // x ∈ J ∧ x ≠ 0},
        ∃ q : {x : R // x ∈ J ∧ x ≠ 0},
          (∀ w ∈ rAnn p.1, w ∈ rAnn q.1) ∧ ∃ w ∈ rAnn q.1, w ∉ rAnn p.1 := by
      rintro ⟨x, hxJ, hxne⟩
      obtain ⟨z, hzJ, hzne, hle, w, hwz, hwx⟩ := hnomax x hxJ hxne
      exact ⟨⟨z, hzJ, hzne⟩, hle, w, hwz, hwx⟩
    choose next hnext using hstep
    let seq : ℕ → {x : R // x ∈ J ∧ x ≠ 0} := fun n => Nat.rec ⟨x0, hx0J, hx0ne⟩ (fun _ cur => next cur) n
    exact no_strict_asc_rAnn hns hud ⟨fun n => (seq n).1, fun n => hnext (seq n)⟩
  obtain ⟨x, hxJ, hxne, hxmax⟩ := hmax
  -- Step 2: By semiprimeness, ∃ r, x * r * x ≠ 0. Set a := x * r ∈ J!
  have hex_r : ∃ r : R, x * r * x ≠ 0 := by
    by_contra h0; push Not at h0; exact hxne (hsp x h0)
  obtain ⟨r, hr⟩ := hex_r
  refine ⟨x * r, J.mul_right_mem hxJ r, fun h => hr (by simp [h]), ?_⟩
  intro s hs
  have hxrxJ : x * r * x ∈ J := J.mul_right_mem (J.mul_right_mem hxJ r) x
  have hle : ∀ w ∈ rAnn x, w ∈ rAnn (x * r * x) := by
    intro w hw
    show (x * r * x) * w = 0
    rw [mul_assoc, mul_assoc, show x * w = 0 from hw, mul_zero, mul_zero]
  have heq := hxmax (x * r * x) hxrxJ hr hle
  have hrs : r * s ∈ rAnn (x * r * x) := by
    show (x * r * x) * (r * s) = 0
    have : (x * r * x) * (r * s) = (x * r) * ((x * r) * s) := by simp [mul_assoc]
    rw [this, hs]
  have hxin : r * s ∈ rAnn x := heq (r * s) hrs
  show (x * r) * s = 0
  rw [mul_assoc]
  exact hxin

/-- **Main Theorem (MathOverflow 471764, Goldie 1960)**:
Let `R` be a semiprime, right nonsingular ring of finite right uniform dimension.
For every nonzero right ideal `I` of `R`, there exists `y ∈ I` such that
`I ∩ r.ann_R(y) = {0}` (i.e. `∀ x ∈ I, y * x = 0 → x = 0`). -/
theorem main {R : Type*} [Ring R]
    (hsp : IsSemiprime R) (hns : IsRightNonsingular R) (hud : HasFiniteRightUniformDim R)
    (I : RightIdeal R) (hIne : ∃ z ∈ I, z ≠ 0) :
    ∃ y ∈ I, ∀ x ∈ I, y * x = 0 → x = 0 := by
  by_contra hfail
  push Not at hfail
  -- Build an infinite sequence a : ℕ → R in I such that:
  -- (1) a_k ∈ I \ {0}, (2) a_k * (a_k * r) = 0 → a_k * r = 0,
  -- (3) ∀ j < k, a_j * a_k = 0, and (4) principalRight (a_k) are independent!
  -- Package finite prefix of length k as a structure!
  let Good (k : ℕ) :=
    { a : Fin k → R //
      (∀ i, a i ∈ I) ∧
      (∀ i, a i ≠ 0) ∧
      (∀ i, ∀ r : R, a i * (a i * r) = 0 → a i * r = 0) ∧
      (∀ i j : Fin k, i.val < j.val → a i * a j = 0) ∧
      (∀ r : Fin k → R, (∑ i : Fin k, a i * r i) = 0 → ∀ i, a i * r i = 0) }
  have hstep_exists : ∀ (k : ℕ) (g : Good k),
      ∃ g' : Good (k + 1), ∀ i : Fin k, g'.1 i.castSucc = g.1 i := by
    intro k ⟨a, haI, hane, hanil, haorth, haindep⟩
    -- Let y = ∑ i, a i ∈ I
    have hyI : (∑ i : Fin k, a i) ∈ I := by
      have hfin : ∀ (s : Finset (Fin k)), (∑ i ∈ s, a i) ∈ I := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [I.zero_mem]
        | @insert u t hut iht =>
          rw [Finset.sum_insert hut]
          exact I.add_mem (haI u) iht
      exact hfin Finset.univ
    let y : R := ∑ i : Fin k, a i
    let J : RightIdeal R := interRight I (rAnn y)
    obtain ⟨w0, hw0I, hw0y, hw0ne⟩ := hfail y hyI
    have hJne : ∃ z ∈ J, z ≠ 0 := ⟨w0, ⟨hw0I, hw0y⟩, hw0ne⟩
    obtain ⟨b, hbJ, hbne, hbnil⟩ := exists_nonnil_disjoint hsp hns hud J hJne
    have hbI : b ∈ I := hbJ.1
    have hby : y * b = 0 := hbJ.2
    -- Crucial fact: y * x = 0 implies a_i * x = 0 for every i : Fin k!
    have hkill : ∀ x : R, y * x = 0 → ∀ i : Fin k, a i * x = 0 := by
      intro x hx
      have hsum0 : (∑ i : Fin k, a i * x) = 0 := by
        rw [← Finset.sum_mul]; exact hx
      exact haindep (fun _ => x) hsum0
    have ha_b : ∀ i : Fin k, a i * b = 0 := hkill b hby
    -- Define extended family a' = Fin.snoc a b
    let a' : Fin (k + 1) → R := Fin.snoc a b
    refine ⟨⟨a', ?_, ?_, ?_, ?_, ?_⟩, fun i => by simp [a']⟩
    · intro i; exact Fin.lastCases (by simp [a', hbI]) (fun j => by simp [a', haI j]) i
    · intro i; exact Fin.lastCases (by simp [a', hbne]) (fun j => by simp [a', hane j]) i
    · intro i; exact Fin.lastCases (by simp [a']; exact hbnil) (fun j => by simp [a']; exact hanil j) i
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; simp at hij; omega
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; simp [a', ha_b i']
        · intro hij; simp [a']; exact haorth i' j' hij
    · intro r hr
      rw [Fin.sum_univ_castSucc] at hr
      simp only [a', Fin.snoc_castSucc, Fin.snoc_last] at hr
      -- Show b * r (Fin.last k) = 0:
      -- Let u := ∑ i : Fin k, a i * r i.castSucc = -(b * r (Fin.last k)) ∈ J = I ∩ rAnn y!
      have hu_eq : (∑ i : Fin k, a i * r i.castSucc) = -(b * r (Fin.last k)) :=
        eq_neg_of_add_eq_zero_left hr
      have hu_in_y : y * (∑ i : Fin k, a i * r i.castSucc) = 0 := by
        rw [hu_eq, mul_neg, ← mul_assoc, hby, zero_mul, neg_zero]
      -- From y * u = 0, hkill gives a_i * u = 0 for all i : Fin k!
      have hkill_u := hkill _ hu_in_y
      -- By induction on i.val, prove a i * r i.castSucc = 0 for all i : Fin k!
      have hzero_prev : ∀ m : ℕ, ∀ i : Fin k, i.val < m → a i * r i.castSucc = 0 := by
        intro m
        induction m with
        | zero => intro i hi; omega
        | succ m' ihm' =>
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ihm' i hlt
          · have haiu : a i * (∑ j : Fin k, a j * r j.castSucc) = 0 := hkill_u i
            rw [Finset.mul_sum] at haiu
            have hsingle : (∑ j : Fin k, a i * (a j * r j.castSucc)) = a i * (a i * r i.castSucc) := by
              refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · have hj0 : a j * r j.castSucc = 0 := ihm' j (by omega)
                rw [hj0, mul_zero]
              · rw [← mul_assoc, haorth i j hgt, zero_mul]
            rw [hsingle] at haiu
            exact hanil i (r i.castSucc) haiu
      have hprev0 : ∀ j : Fin k, a j * r j.castSucc = 0 :=
        fun j => hzero_prev k j j.isLt
      have hlast0 : b * r (Fin.last k) = 0 := by
        have hsum0 : (∑ j : Fin k, a j * r j.castSucc) = 0 :=
          Finset.sum_eq_zero fun j _ => hprev0 j
        rw [hsum0, zero_add] at hr
        exact hr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [a', hlast0]
      · simp [a', hprev0 j]
  choose hstep hstep_ext using hstep_exists
  -- Now iterate hstep from k = 0 to construct an infinite independent family of nonzero right ideals!
  let base : Good 0 :=
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
     fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  let tower : (k : ℕ) → Good k := fun k => Nat.rec base hstep k
  -- Notice tower (k+1).1 (Fin.castSucc i) = (tower k).1 i
  have htower_ext : ∀ k (i : Fin k), (tower (k + 1)).1 i.castSucc = (tower k).1 i :=
    fun k i => hstep_ext k (tower k) i
  have htower_le : ∀ {m k : ℕ} (hmk : m ≤ k) (i : Fin m),
      (tower k).1 ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩ = (tower m).1 i := by
    intro m k hmk
    induction hmk with
    | refl => intro i; rfl
    | @step k' hmk' ih =>
      intro i
      have h1 := htower_ext k' ⟨i.val, lt_of_lt_of_le i.isLt hmk'⟩
      simpa using h1.trans (ih i)
  let seq : ℕ → R := fun n => (tower (n + 1)).1 (Fin.last n)
  apply hud
  refine ⟨fun n => principalRight (seq n), ?_, ?_⟩
  · intro n
    refine ⟨seq n, ⟨1, by simp⟩, (tower (n + 1)).2.2.1 (Fin.last n)⟩
  · intro k x hx hsum
    have hcoeff : ∀ i : Fin k, ∃ r : R, x i = (tower k).1 i * r := by
      intro i
      obtain ⟨r, hr⟩ := hx i
      refine ⟨r, ?_⟩
      rw [hr]
      have heq : seq i.val = (tower k).1 i := by
        simpa [seq] using (htower_le (show i.val + 1 ≤ k by omega) (Fin.last i.val)).symm
      rw [heq]
    choose r hr using hcoeff
    have hsum' : (∑ i : Fin k, (tower k).1 i * r i) = 0 := by
      simpa only [← hr] using hsum
    have hz := (tower k).2.2.2.2.2 r hsum'
    intro i
    rw [hr i, hz i]

end LtsSprint.MO471764

#print axioms LtsSprint.MO471764.main
