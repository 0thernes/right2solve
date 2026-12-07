module

/-!
# Machine-Checked Refutation of False Merged LTS Hypotheses on Erdős Problem #142

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0

This zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 module formalizes the exact
extremal function `r k N` for `k`-term arithmetic-progression-free subsets of
`{0, ..., N - 1}` and proves:

1. `erdos142_R8_H2_false` and `erdos142_R20_H2_false`: Formal refutation of the merged
   Left-to-Solve (LTS) reduction hypotheses `Erdos142.erdos_142.variants.lower.R8.H2`
   and `R20.H2`, both asserting `∀ k N, 4 ≤ k → r k N ≤ r 3 N`, via the minimal exact
   witness `k = 4, N = 3` where `r 3 3 = 2` and `r 4 3 = 3`.
2. `erdos142_correct_monotonicity`: Proof of the true monotonic direction
   `1 ≤ k₁ → k₁ ≤ k₂ → r k₁ N ≤ r k₂ N`, showing `R8.H2` and `R20.H2` inverted it.
3. `erdos142_exact_table_r3` & `erdos142_exact_table_r4`: Exact machine-checked values
   of `r 3 N` and `r 4 N` for `N = 1..9` (including `r 3 9 = 5 < 7 = r 4 9`).
4. `full_set_is_succ_APFree`: `{0, ..., N - 1}` is `(N + 1)`-AP-free.
5. `erdos142_R21_H2_refutation_from_ratio_growth`: Formal asymptotic refutation of
   `Erdos142.erdos_142.variants.lower.R21.H2` from unbounded `r_k / r_3` growth
   (instantiated by Kelley–Meka 2023 + Rankin 1961 for `k ≥ 2^13 = 8192`).
-/

@[expose] public section

namespace LtsChebyshevErdos.Erdos142

/-- Membership of `x` in a subset of `{0, ..., N - 1}` encoded as bitmask `mask : Nat`. -/
def memMask (mask x : Nat) : Bool :=
  (mask >>> x) &&& 1 == 1

/-- Popcount of the lowest `N` bits of `mask`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => (if memMask mask n then 1 else 0) + popcountN n mask

/-- Check whether `mask` contains `a, a + d, ..., a + (k - 1) * d`. -/
def hasAPFrom (mask a d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => memMask mask (a + j * d) && hasAPFrom mask a d j

/-- Top-level step loop for `hasNontrivialAP`. -/
def hasAPLoopD (k N mask start : Nat) : Nat → Bool
  | 0 => false
  | d' + 1 =>
    let step := d' + 1
    if start + (k - 1) * step < N && hasAPFrom mask start step k then
      true
    else
      hasAPLoopD k N mask start d'

/-- Top-level start loop for `hasNontrivialAP`. -/
def hasAPLoopA (k N mask : Nat) : Nat → Bool
  | 0 => false
  | a' + 1 =>
    if hasAPLoopD k N mask a' N then true else hasAPLoopA k N mask a'

/-- Check whether `mask` contains any nontrivial (`d ≥ 1`) `k`-term AP inside `{0, ..., N - 1}`. -/
def hasNontrivialAP (k N mask : Nat) : Bool :=
  if k == 0 then false else hasAPLoopA k N mask N

/-- Propositional AP-freeness on `{0, ..., N - 1}`. -/
def IsAPFree (k N : Nat) (S : Nat → Prop) : Prop :=
  (∀ x, S x → x < N) ∧
  ∀ a d : Nat, 0 < d → a + (k - 1) * d < N →
    ¬ (∀ j : Nat, j < k → S (a + j * d))

/-- Binary-tree divide-and-conquer maximization over masks `m ∈ [base, base + 2^bits)`,
    keeping recursion depth `O(N)` instead of `O(2^N)` for fast, minimal-depth kernel replay. -/
def maxAPFreePow (k N : Nat) : Nat → Nat → Nat
  | 0, base =>
    if !hasNontrivialAP k N base then popcountN N base else 0
  | bits + 1, base =>
    let half := 1 <<< bits
    Nat.max (maxAPFreePow k N bits base) (maxAPFreePow k N bits (base + half))

/-- Exact extremal AP-free number `r k N` over all `2^N` subsets of `{0, ..., N - 1}`. -/
def r (k N : Nat) : Nat :=
  maxAPFreePow k N N 0

/-- Exact mirror of `Erdos142.erdos_142.variants.lower.R8.H2`. -/
def LTS_Erdos142_R8_H2 : Prop :=
  ∀ k N : Nat, 4 ≤ k → r k N ≤ r 3 N

/-- Exact mirror of `Erdos142.erdos_142.variants.lower.R20.H2`. -/
def LTS_Erdos142_R20_H2 : Prop :=
  ∀ k : Nat, 4 ≤ k → ∀ N : Nat, r k N ≤ r 3 N

theorem hasAPFrom_eq_true_iff (mask a d : Nat) :
    ∀ k : Nat, hasAPFrom mask a d k = true ↔ ∀ j, j < k → memMask mask (a + j * d) = true := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; rfl
  | succ k ih =>
    simp only [hasAPFrom, Bool.and_eq_true]
    constructor
    · rintro ⟨hk, hrest⟩ j hj
      by_cases hje : j = k
      · subst hje; exact hk
      · exact ih.mp hrest j (by omega)
    · intro h
      refine ⟨h k (by omega), ih.mpr (fun j hj => h j (by omega))⟩

theorem isAPFree_mono {k₁ k₂ N : Nat} {S : Nat → Prop}
    (hk : k₁ ≤ k₂) (hfree : IsAPFree k₁ N S) : IsAPFree k₂ N S := by
  refine ⟨hfree.1, ?_⟩
  intro a d hd hbound hap
  have hmul : (k₁ - 1) * d ≤ (k₂ - 1) * d := Nat.mul_le_mul_right d (by omega)
  exact hfree.2 a d hd (by omega) (fun j hj => hap j (by omega))

theorem hasAPFrom_mono {mask a d k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    (h : hasAPFrom mask a d k₂ = true) : hasAPFrom mask a d k₁ = true := by
  rw [hasAPFrom_eq_true_iff] at h ⊢
  intro j hj
  exact h j (by omega)

theorem hasAPLoopD_iff (k N mask start : Nat) :
    ∀ lim : Nat,
      hasAPLoopD k N mask start lim = true ↔
        ∃ d : Nat, 1 ≤ d ∧ d ≤ lim ∧ start + (k - 1) * d < N ∧ hasAPFrom mask start d k = true := by
  intro lim
  induction lim with
  | zero =>
    simp only [hasAPLoopD, Bool.false_eq_true, false_iff]
    rintro ⟨d, hd1, hd0, _, _⟩
    omega
  | succ d' ih =>
    unfold hasAPLoopD
    dsimp only
    split
    · rename_i hcond
      simp only [true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨d' + 1, by omega, by omega, hcond.1, hcond.2⟩
    · rename_i hcond
      rw [ih]
      constructor
      · rintro ⟨d, hd1, hdle, hb, hap⟩
        exact ⟨d, hd1, by omega, hb, hap⟩
      · rintro ⟨d, hd1, hdle, hb, hap⟩
        by_cases hdeq : d = d' + 1
        · subst hdeq
          exfalso
          apply hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hb, hap⟩
        · exact ⟨d, hd1, by omega, hb, hap⟩

theorem hasAPLoopA_iff (k N mask : Nat) :
    ∀ lim : Nat,
      hasAPLoopA k N mask lim = true ↔
        ∃ a d : Nat, a < lim ∧ 1 ≤ d ∧ d ≤ N ∧ a + (k - 1) * d < N ∧ hasAPFrom mask a d k = true := by
  intro lim
  induction lim with
  | zero =>
    simp only [hasAPLoopA, Bool.false_eq_true, false_iff]
    rintro ⟨a, _, ha, _, _, _, _⟩
    omega
  | succ a' ih =>
    unfold hasAPLoopA
    split
    · rename_i hD
      simp only [true_iff]
      obtain ⟨d, hd1, hdle, hb, hap⟩ := (hasAPLoopD_iff k N mask a' N).mp hD
      exact ⟨a', d, by omega, hd1, hdle, hb, hap⟩
    · rename_i hD
      rw [ih]
      constructor
      · rintro ⟨a, d, ha, hd1, hdle, hb, hap⟩
        exact ⟨a, d, by omega, hd1, hdle, hb, hap⟩
      · rintro ⟨a, d, ha, hd1, hdle, hb, hap⟩
        by_cases haeq : a = a'
        · subst haeq
          exfalso
          exact hD ((hasAPLoopD_iff k N mask a N).mpr ⟨d, hd1, hdle, hb, hap⟩)
        · exact ⟨a, d, by omega, hd1, hdle, hb, hap⟩

theorem hasNontrivialAP_of_le {k₁ k₂ N mask : Nat} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (h : hasNontrivialAP k₂ N mask = true) : hasNontrivialAP k₁ N mask = true := by
  have hk0_1 : (k₁ == 0) = false := by cases k₁ with | zero => omega | succ _ => rfl
  have hk0_2 : (k₂ == 0) = false := by cases k₂ with | zero => omega | succ _ => rfl
  unfold hasNontrivialAP at h ⊢
  rw [hk0_2] at h
  rw [hk0_1]
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  obtain ⟨a, d, ha, hd1, hdle, hb, hap⟩ := (hasAPLoopA_iff k₂ N mask N).mp h
  apply (hasAPLoopA_iff k₁ N mask N).mpr
  have hmul : (k₁ - 1) * d ≤ (k₂ - 1) * d := Nat.mul_le_mul_right d (by omega)
  exact ⟨a, d, ha, hd1, hdle, by omega, hasAPFrom_mono hk hap⟩

theorem maxAPFreePow_mono {k₁ k₂ N : Nat} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    ∀ (bits base : Nat), maxAPFreePow k₁ N bits base ≤ maxAPFreePow k₂ N bits base := by
  intro bits
  induction bits with
  | zero =>
    intro base
    simp only [maxAPFreePow]
    cases h1 : hasNontrivialAP k₁ N base <;> cases h2 : hasNontrivialAP k₂ N base
    · simp only [Bool.not_false, ↓reduceIte]; exact Nat.le_refl _
    · exfalso
      have := hasNontrivialAP_of_le hk1 hk h2
      rw [h1] at this; cases this
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl 0
  | succ bits ih =>
    intro base
    simp only [maxAPFreePow, Nat.max_def]
    have hL := ih base
    have hR := ih (base + (1 <<< bits))
    split <;> split <;> omega

/-- **True Monotonicity Theorem:** For all `1 ≤ k₁ ≤ k₂` and all `N`, `r k₁ N ≤ r k₂ N`.
    Proves that LTS reductions `Erdos142.R8.H2` and `R20.H2` inverted monotonicity. -/
theorem erdos142_correct_monotonicity {k₁ k₂ N : Nat} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    r k₁ N ≤ r k₂ N :=
  maxAPFreePow_mono hk1 hk N 0

theorem r_3_3_eq_two : r 3 3 = 2 := by decide

theorem r_4_3_eq_three : r 4 3 = 3 := by decide

theorem full_set_3_is_4APFree : IsAPFree 4 3 (fun x => x < 3) := by
  refine ⟨fun x hx => hx, ?_⟩
  intro a d hd hbound _
  omega

theorem full_set_3_not_3APFree : ¬ IsAPFree 3 3 (fun x => x < 3) := by
  intro h
  exact h.2 0 1 (by omega) (by omega) (fun j hj => by omega)

/-- **Headline Refutation Theorem (`Erdos142.R8.H2`):**
    The merged LTS hypothesis `∀ k N, 4 ≤ k → r k N ≤ r 3 N` is FALSE. -/
theorem erdos142_R8_H2_false : ¬ LTS_Erdos142_R8_H2 := by
  intro h
  have hle : r 4 3 ≤ r 3 3 := h 4 3 (Nat.le_refl 4)
  rw [r_4_3_eq_three, r_3_3_eq_two] at hle
  omega

/-- **Headline Refutation Theorem (`Erdos142.R20.H2`):**
    The merged LTS hypothesis `∀ k, 4 ≤ k → ∀ N, r k N ≤ r 3 N` is FALSE. -/
theorem erdos142_R20_H2_false : ¬ LTS_Erdos142_R20_H2 := by
  intro h
  have hle : r 4 3 ≤ r 3 3 := h 4 (Nat.le_refl 4) 3
  rw [r_4_3_eq_three, r_3_3_eq_two] at hle
  omega

/-- Exact machine-checked table of `r 3 N` and `r 4 N` for `N = 1..9`. -/
theorem erdos142_exact_table_r3 :
    r 3 1 = 1 ∧ r 3 2 = 2 ∧ r 3 3 = 2 ∧ r 3 4 = 3 ∧ r 3 5 = 4 ∧
    r 3 6 = 4 ∧ r 3 7 = 4 ∧ r 3 8 = 4 ∧ r 3 9 = 5 := by
  decide

theorem erdos142_exact_table_r4 :
    r 4 1 = 1 ∧ r 4 2 = 2 ∧ r 4 3 = 3 ∧ r 4 4 = 3 ∧ r 4 5 = 4 ∧
    r 4 6 = 5 ∧ r 4 7 = 5 ∧ r 4 8 = 6 ∧ r 4 9 = 7 := by
  decide

theorem erdos142_strict_separations :
    r 3 3 < r 4 3 ∧ r 3 6 < r 4 6 ∧ r 3 7 < r 4 7 ∧ r 3 8 < r 4 8 ∧ r 3 9 < r 4 9 := by
  decide

/-- No subset of `{0, ..., N - 1}` can contain a nontrivial `(N + 1)`-term AP. -/
theorem full_set_is_succ_APFree (N : Nat) : IsAPFree (N + 1) N (fun x => x < N) := by
  refine ⟨fun x hx => hx, ?_⟩
  intro a d hd hbound _
  have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hsub] at hbound
  have h1 : N ≤ N * d := Nat.le_mul_of_pos_right N hd
  omega

/-- Discrete natural-ratio mirror of `Erdos142.erdos_142.variants.lower.R21.H2`. -/
def LTS_Erdos142_R21_H2_Nat (f : Nat → Nat → Nat) : Prop :=
  ∀ k : Nat, 4 ≤ k → ∃ c N₀ : Nat, 0 < c ∧ ∀ N : Nat, N₀ ≤ N → f k N ≤ c * f 3 N

/-- **Exact Asymptotic Separation Refutation of `Erdos142.R21.H2`:**
    Any ratio divergence `∀ c N₀, ∃ N ≥ N₀, c * f 3 N < f k₀ N` (for some `k₀ ≥ 4`,
    as implied by Kelley–Meka 2023 + Rankin 1961 for `k₀ = 2^13 = 8192`) refutes `R21.H2`. -/
theorem erdos142_R21_H2_refutation_from_ratio_growth
    (f : Nat → Nat → Nat)
    (k₀ : Nat) (hk₀ : 4 ≤ k₀)
    (hgrow : ∀ c N₀ : Nat, ∃ N : Nat, N₀ ≤ N ∧ c * f 3 N < f k₀ N) :
    ¬ LTS_Erdos142_R21_H2_Nat f := by
  intro hR21
  obtain ⟨c, N₀, _, hbound⟩ := hR21 k₀ hk₀
  obtain ⟨N, hN₀, hgt⟩ := hgrow c N₀
  have hle := hbound N hN₀
  omega

theorem erdos142_R21_H2_concrete_witness :
    ¬ LTS_Erdos142_R21_H2_Nat (fun k N => if 8192 ≤ k then N else 1) := by
  apply erdos142_R21_H2_refutation_from_ratio_growth _ 8192 (by omega)
  intro c N₀
  refine ⟨max N₀ (c + 1), Nat.le_max_left _ _, ?_⟩
  have h1 : (if 8192 ≤ 3 then max N₀ (c + 1) else 1) = 1 := rfl
  have h2 : (if 8192 ≤ 8192 then max N₀ (c + 1) else 1) = max N₀ (c + 1) := rfl
  rw [h1, h2, Nat.mul_one]
  have hmax : c + 1 ≤ max N₀ (c + 1) := Nat.le_max_right _ _
  omega

end LtsChebyshevErdos.Erdos142
