-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse.FOLanguage

/-!
# Constructive Ehrenfeucht-Fraisse Back-and-Forth Theorem for Block-Ordered Colored Graphs

Proves Theorem B2 (Threshold Profile Invariance) in zero-Mathlib Lean 4.35.0 without
`Classical.choice`:
If two finite `c`-colored edgeless graphs `(m₁, L₁)` and `(m₂, L₂)` agree on their
`(2^q - 1)`-capped color-type multiplicities for every complete color type `t < 2^c`,
then they satisfy the exact same ordered FO sentences of quantifier rank `≤ q` under
their canonical block-grouped linear orders `blockOrder L₁` and `blockOrder L₂`.
-/

@[expose] public section

namespace LTSErrataCollapse.EF

open LTSErrataCollapse.FO

/-- Bit `i` of a natural number `t` as a `Bool`. -/
def bitAt (t i : Nat) : Bool :=
  (t / (2 ^ i)) % 2 == 1

/-- LSB-first natural-number encoding of the first `k` color bits of vertex `v`. -/
def colorCodeAux {c m : Nat} (L : Coloring c m) (v : Fin m) : (k : Nat) → k ≤ c → Nat
  | 0, _ => 0
  | k + 1, hk =>
    colorCodeAux L v k (by omega) + (if L ⟨k, hk⟩ v then 2 ^ k else 0)

/-- Complete `c`-bit color type of vertex `v`, in `[0, 2^c)`. -/
def colorCode {c m : Nat} (L : Coloring c m) (v : Fin m) : Nat :=
  colorCodeAux L v c (Nat.le_refl c)

theorem colorCodeAux_lt {c m : Nat} (L : Coloring c m) (v : Fin m) :
    ∀ (k : Nat) (hk : k ≤ c), colorCodeAux L v k hk < 2 ^ k
  | 0, _ => by simp [colorCodeAux]
  | k + 1, hk => by
    have ih := colorCodeAux_lt L v k (by omega)
    dsimp [colorCodeAux]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    cases L ⟨k, hk⟩ v <;> simp <;> omega

theorem colorCode_lt {c m : Nat} (L : Coloring c m) (v : Fin m) :
    colorCode L v < 2 ^ c :=
  colorCodeAux_lt L v c (Nat.le_refl c)

theorem bitAt_colorCodeAux {c m : Nat} (L : Coloring c m) (v : Fin m) :
    ∀ (k : Nat) (hk : k ≤ c) (i : Nat) (hi : i < k),
      bitAt (colorCodeAux L v k hk) i = L ⟨i, by omega⟩ v
  | 0, _, _, hi => by omega
  | k + 1, hk, i, hi => by
    dsimp [colorCodeAux]
    by_cases heq : i = k
    · subst heq
      have hlt := colorCodeAux_lt L v i (by omega)
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      unfold bitAt
      cases hval : L ⟨i, hk⟩ v
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
        rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
        rfl
    · have hik : i < k := by omega
      have ih := bitAt_colorCodeAux L v k (by omega) i hik
      cases hval : L ⟨k, hk⟩ v
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · simp only [↓reduceIte]
        unfold bitAt at ih ⊢
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have hdecomp : 2 ^ k = (2 * 2 ^ (k - i - 1)) * 2 ^ i := by
          have hk1 : k = (k - i - 1) + 1 + i := by omega
          conv => lhs; rw [hk1, Nat.pow_add, Nat.pow_succ]
          rw [Nat.mul_comm (2 ^ (k - i - 1)) 2]
        rw [hdecomp, Nat.add_mul_div_right _ _ hpos]
        have hmod : (colorCodeAux L v k (by omega) / 2 ^ i + 2 * 2 ^ (k - i - 1)) % 2 =
            (colorCodeAux L v k (by omega) / 2 ^ i) % 2 := by
          omega
        rw [hmod]
        exact ih

theorem bitAt_colorCode {c m : Nat} (L : Coloring c m) (v : Fin m) (i : Fin c) :
    bitAt (colorCode L v) i.val = L i v :=
  bitAt_colorCodeAux L v c (Nat.le_refl c) i.val i.isLt

theorem colorCode_eq_iff {c m₁ m₂ : Nat} (L₁ : Coloring c m₁) (L₂ : Coloring c m₂)
    (v₁ : Fin m₁) (v₂ : Fin m₂) :
    colorCode L₁ v₁ = colorCode L₂ v₂ ↔ ∀ i : Fin c, L₁ i v₁ = L₂ i v₂ := by
  constructor
  · intro h i
    rw [← bitAt_colorCode L₁ v₁ i, ← bitAt_colorCode L₂ v₂ i, h]
  · intro h
    suffices ∀ (k : Nat) (hk : k ≤ c),
        colorCodeAux L₁ v₁ k hk = colorCodeAux L₂ v₂ k hk from
      this c (Nat.le_refl c)
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      dsimp [colorCodeAux]
      rw [ih (by omega), h ⟨j, hk⟩]

/-- Canonical block-grouped strict linear order on `Fin m`: vertices are ordered first
by complete color type `colorCode L v`, and within each monochromatic block by `v.val`. -/
def blockOrder {c m : Nat} (L : Coloring c m) : SLO m where
  lt x y := decide (colorCode L x < colorCode L y ∨
                    (colorCode L x = colorCode L y ∧ x.val < y.val))
  irrefl x := by simp
  trans x y z h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  trichot x y := by
    by_cases h1 : colorCode L x < colorCode L y ∨ (colorCode L x = colorCode L y ∧ x.val < y.val)
    · exact Or.inr (Or.inl (by simp [h1]))
    · by_cases h2 : colorCode L y < colorCode L x ∨ (colorCode L y = colorCode L x ∧ y.val < x.val)
      · exact Or.inr (Or.inr (by simp [h2]))
      · left; exact Fin.ext (by omega)

/-- Number of vertices `j < k` having color code `t`. -/
def countBelow {c m : Nat} (L : Coloring c m) (t : Nat) : (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countBelow L t k (by omega) + (if colorCode L ⟨k, hk⟩ = t then 1 else 0)

/-- Total multiplicity of color type `t` in `(m, L)`. -/
def blockCount {c m : Nat} (L : Coloring c m) (t : Nat) : Nat :=
  countBelow L t m (Nat.le_refl m)

/-- Zero-based rank of vertex `v` inside its own monochromatic block. -/
def rankInBlock {c m : Nat} (L : Coloring c m) (v : Fin m) : Nat :=
  countBelow L (colorCode L v) v.val (by omega)

theorem countBelow_mono {c m : Nat} (L : Coloring c m) (t : Nat) :
    ∀ {k₁ k₂ : Nat} (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m), k₁ ≤ k₂ →
      countBelow L t k₁ h₁ ≤ countBelow L t k₂ h₂ := by
  intro k₁ k₂ h₁ h₂ hle
  induction k₂ with
  | zero =>
    have hk1 : k₁ = 0 := by omega
    subst hk1; exact Nat.le_refl _
  | succ j ih =>
    by_cases heq : k₁ = j + 1
    · subst heq; exact Nat.le_refl _
    · have hle' : k₁ ≤ j := by omega
      have h1 := ih (by omega) hle'
      dsimp [countBelow]
      omega

theorem countBelow_step_eq {c m : Nat} (L : Coloring c m) (t : Nat)
    (v : Fin m) (hv : colorCode L v = t) :
    countBelow L t (v.val + 1) (by omega) = countBelow L t v.val (by omega) + 1 := by
  dsimp [countBelow]
  simp [hv]

theorem rankInBlock_lt_blockCount {c m : Nat} (L : Coloring c m) (v : Fin m) :
    rankInBlock L v < blockCount L (colorCode L v) := by
  have h1 := countBelow_step_eq L (colorCode L v) v rfl
  have h2 := countBelow_mono L (colorCode L v) (by omega : v.val + 1 ≤ m) (Nat.le_refl m) (by omega)
  unfold rankInBlock blockCount
  omega

theorem rankInBlock_lt_of_val_lt {c m : Nat} (L : Coloring c m) {u v : Fin m}
    (hc : colorCode L u = colorCode L v) (hlt : u.val < v.val) :
    rankInBlock L u < rankInBlock L v := by
  unfold rankInBlock
  rw [← hc]
  have h1 := countBelow_step_eq L (colorCode L u) u rfl
  have h2 := countBelow_mono L (colorCode L u) (by omega : u.val + 1 ≤ m) (by omega : v.val ≤ m) (by omega)
  omega

theorem rankInBlock_lt_iff {c m : Nat} (L : Coloring c m) {u v : Fin m}
    (hc : colorCode L u = colorCode L v) :
    rankInBlock L u < rankInBlock L v ↔ u.val < v.val := by
  constructor
  · intro hlt
    by_cases huv : u.val < v.val
    · exact huv
    · by_cases hvu : v.val < u.val
      · have hbad := rankInBlock_lt_of_val_lt L hc.symm hvu
        omega
      · have heq : u = v := Fin.ext (by omega)
        subst heq; omega
  · exact rankInBlock_lt_of_val_lt L hc

theorem rankInBlock_eq_iff {c m : Nat} (L : Coloring c m) {u v : Fin m}
    (hc : colorCode L u = colorCode L v) :
    rankInBlock L u = rankInBlock L v ↔ u = v := by
  constructor
  · intro h
    by_cases huv : u.val < v.val
    · have := rankInBlock_lt_of_val_lt L hc huv; omega
    · by_cases hvu : v.val < u.val
      · have := rankInBlock_lt_of_val_lt L hc.symm hvu; omega
      · exact Fin.ext (by omega)
  · intro h; subst h; rfl

theorem exists_of_countBelow {c m : Nat} (L : Coloring c m) (t : Nat) :
    ∀ (k : Nat) (hk : k ≤ m) (r : Nat), r < countBelow L t k hk →
      ∃ v : Fin m, v.val < k ∧ colorCode L v = t ∧ rankInBlock L v = r
  | 0, _, _, hr => by simp [countBelow] at hr
  | k + 1, hk, r, hr => by
    dsimp [countBelow] at hr
    by_cases hprev : r < countBelow L t k (by omega)
    · obtain ⟨v, hvk, hvc, hvr⟩ := exists_of_countBelow L t k (by omega) r hprev
      exact ⟨v, by omega, hvc, hvr⟩
    · by_cases hcol : colorCode L ⟨k, hk⟩ = t
      · refine ⟨⟨k, hk⟩, by dsimp only; omega, hcol, ?_⟩
        unfold rankInBlock
        rw [hcol]
        dsimp only
        simp only [hcol, ↓reduceIte] at hr
        omega
      · simp only [hcol, ↓reduceIte, Nat.add_zero] at hr
        omega

/-- Every rank `r < blockCount L t` is realized by a vertex of color `t`. -/
theorem exists_of_rank {c m : Nat} (L : Coloring c m) (t r : Nat) (hr : r < blockCount L t) :
    ∃ v : Fin m, colorCode L v = t ∧ rankInBlock L v = r := by
  obtain ⟨v, _, hvc, hvr⟩ := exists_of_countBelow L t m (Nat.le_refl m) r hr
  exact ⟨v, hvc, hvr⟩

/-- `T`-threshold equality of natural numbers: equal or both `≥ T`. -/
def threshEq (T a b : Nat) : Prop :=
  min a T = min b T

theorem threshEq_symm {T a b : Nat} (h : threshEq T a b) : threshEq T b a :=
  h.symm

theorem threshEq_mono {T₁ T₂ a b : Nat} (hle : T₁ ≤ T₂) (h : threshEq T₂ a b) :
    threshEq T₁ a b := by
  unfold threshEq at h ⊢
  omega

/-- Key 1-line additivity lemma for `threshEq`. -/
theorem threshEq_add {T a₁ a₂ b₁ b₂ : Nat}
    (ha : threshEq T a₁ a₂) (hb : threshEq T b₁ b₂) :
    threshEq T (a₁ + b₁) (a₂ + b₂) := by
  unfold threshEq at ha hb ⊢
  omega

/-- Key 3-case linear-order interval-splitting lemma (`2*T + 1 = 2^(q+1) - 1`). -/
theorem threshEq_split {T g₁ g₂ d₁ : Nat}
    (hg : threshEq (2 * T + 1) g₁ g₂) (hd : d₁ < g₁) :
    ∃ d₂ : Nat, d₂ < g₂ ∧ threshEq T d₁ d₂ ∧ threshEq T (g₁ - 1 - d₁) (g₂ - 1 - d₂) := by
  unfold threshEq at hg ⊢
  by_cases hleft : d₁ < T
  · refine ⟨d₁, by omega, by omega, by omega⟩
  · by_cases hright : g₁ - 1 - d₁ < T
    · refine ⟨g₂ - 1 - (g₁ - 1 - d₁), by omega, by omega, by omega⟩
    · refine ⟨T, by omega, by omega, by omega⟩

/-- Exact `q`-round Ehrenfeucht-Fraisse back-and-forth invariant on block-ordered
`c`-colored finite graphs (threshold `T = 2^q - 1`). -/
structure EFMatch {c m₁ m₂ k : Nat} (q : Nat)
    (L₁ : Coloring c m₁) (L₂ : Coloring c m₂)
    (ρ₁ : Fin k → Fin m₁) (ρ₂ : Fin k → Fin m₂) : Prop where
  hcount : ∀ t : Nat, t < 2 ^ c → threshEq (2 ^ q - 1) (blockCount L₁ t) (blockCount L₂ t)
  hcol   : ∀ i : Fin k, colorCode L₁ (ρ₁ i) = colorCode L₂ (ρ₂ i)
  hord   : ∀ i j : Fin k,
             (blockOrder L₁).lt (ρ₁ i) (ρ₁ j) = (blockOrder L₂).lt (ρ₂ i) (ρ₂ j)
  heq    : ∀ i j : Fin k, (ρ₁ i = ρ₁ j) ↔ (ρ₂ i = ρ₂ j)
  hleft  : ∀ i : Fin k,
             threshEq (2 ^ q - 1) (rankInBlock L₁ (ρ₁ i)) (rankInBlock L₂ (ρ₂ i))
  hright : ∀ i : Fin k,
             threshEq (2 ^ q - 1)
               (blockCount L₁ (colorCode L₁ (ρ₁ i)) - 1 - rankInBlock L₁ (ρ₁ i))
               (blockCount L₂ (colorCode L₂ (ρ₂ i)) - 1 - rankInBlock L₂ (ρ₂ i))
  hgap   : ∀ i j : Fin k,
             colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ j) →
             rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ (ρ₁ j) →
             threshEq (2 ^ q - 1)
               (rankInBlock L₁ (ρ₁ j) - rankInBlock L₁ (ρ₁ i) - 1)
               (rankInBlock L₂ (ρ₂ j) - rankInBlock L₂ (ρ₂ i) - 1)

theorem EFMatch.rank_lt_iff {c m₁ m₂ k q : Nat} {L₁ : Coloring c m₁} {L₂ : Coloring c m₂}
    {ρ₁ : Fin k → Fin m₁} {ρ₂ : Fin k → Fin m₂}
    (M : EFMatch q L₁ L₂ ρ₁ ρ₂) {i j : Fin k}
    (hc : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ j)) :
    rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ (ρ₁ j) ↔
    rankInBlock L₂ (ρ₂ i) < rankInBlock L₂ (ρ₂ j) := by
  have hc2 : colorCode L₂ (ρ₂ i) = colorCode L₂ (ρ₂ j) := by
    rw [← M.hcol i, ← M.hcol j, hc]
  rw [rankInBlock_lt_iff L₁ hc, rankInBlock_lt_iff L₂ hc2]
  have ho := M.hord i j
  have h1 : (blockOrder L₁).lt (ρ₁ i) (ρ₁ j) = true ↔ (ρ₁ i).val < (ρ₁ j).val := by
    simp [blockOrder, hc]
  have h2 : (blockOrder L₂).lt (ρ₂ i) (ρ₂ j) = true ↔ (ρ₂ i).val < (ρ₂ j).val := by
    simp [blockOrder, hc2]
  rw [← h1, ← h2, ho]

theorem EFMatch.symm {c m₁ m₂ k q : Nat} {L₁ : Coloring c m₁} {L₂ : Coloring c m₂}
    {ρ₁ : Fin k → Fin m₁} {ρ₂ : Fin k → Fin m₂}
    (M : EFMatch q L₁ L₂ ρ₁ ρ₂) : EFMatch q L₂ L₁ ρ₂ ρ₁ where
  hcount t ht := (M.hcount t ht).symm
  hcol i := (M.hcol i).symm
  hord i j := (M.hord i j).symm
  heq i j := (M.heq i j).symm
  hleft i := (M.hleft i).symm
  hright i := (M.hright i).symm
  hgap i j hc2 hlt2 := by
    have hc1 : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ j) := by
      rw [M.hcol i, M.hcol j, hc2]
    have hlt1 := (M.rank_lt_iff hc1).mpr hlt2
    exact (M.hgap i j hc1 hlt1).symm

theorem EFMatch.weaken {c m₁ m₂ k q₁ q₂ : Nat} {L₁ : Coloring c m₁} {L₂ : Coloring c m₂}
    {ρ₁ : Fin k → Fin m₁} {ρ₂ : Fin k → Fin m₂}
    (hle : q₁ ≤ q₂) (M : EFMatch q₂ L₁ L₂ ρ₁ ρ₂) : EFMatch q₁ L₁ L₂ ρ₁ ρ₂ := by
  have hpow : 2 ^ q₁ - 1 ≤ 2 ^ q₂ - 1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  exact
    { hcount := fun t ht => threshEq_mono hpow (M.hcount t ht)
      hcol := M.hcol
      hord := M.hord
      heq := M.heq
      hleft := fun i => threshEq_mono hpow (M.hleft i)
      hright := fun i => threshEq_mono hpow (M.hright i)
      hgap := fun i j hc hlt => threshEq_mono hpow (M.hgap i j hc hlt) }

/-- Constructive search for an equal pebble in `Fin k`. -/
def findEqPebble {m k : Nat} (ρ : Fin k → Fin m) (a : Fin m) : Option (Fin k) :=
  match k with
  | 0 => none
  | j + 1 =>
    if ρ ⟨j, Nat.lt_succ_self j⟩ = a then some ⟨j, Nat.lt_succ_self j⟩
    else (findEqPebble (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a).map
      (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem findEqPebble_some {m : Nat} :
    ∀ {k : Nat} (ρ : Fin k → Fin m) (a : Fin m) (i : Fin k),
      findEqPebble ρ a = some i → ρ i = a
  | 0, _, _, _, h => by simp [findEqPebble] at h
  | j + 1, ρ, a, i, h => by
    dsimp [findEqPebble] at h
    by_cases hlast : ρ ⟨j, Nat.lt_succ_self j⟩ = a
    · simp only [hlast, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hlast
    · simp only [hlast, ↓reduceIte] at h
      cases hrec : findEqPebble (fun x : Fin j => ρ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) a with
      | none => simp [hrec] at h
      | some idx =>
        simp only [hrec, Option.map_some, Option.some.injEq] at h
        subst h
        exact findEqPebble_some (fun x : Fin j => ρ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) a idx hrec

theorem findEqPebble_none {m : Nat} :
    ∀ {k : Nat} (ρ : Fin k → Fin m) (a : Fin m),
      findEqPebble ρ a = none → ∀ i : Fin k, ρ i ≠ a
  | 0, _, _, _, i => Fin.elim0 i
  | j + 1, ρ, a, h, i => by
    dsimp [findEqPebble] at h
    by_cases hlast : ρ ⟨j, Nat.lt_succ_self j⟩ = a
    · simp [hlast] at h
    · simp only [hlast, ↓reduceIte, Option.map_eq_none_iff] at h
      by_cases hlt : i.val < j
      · exact findEqPebble_none (fun x : Fin j => ρ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) a h ⟨i.val, hlt⟩
      · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hlast

/-- Constructive search for the closest left pebble of color `t` strictly below `r`. -/
def findBestLeft {c m : Nat} (L : Coloring c m) (t r : Nat) :
    {k : Nat} → (Fin k → Fin m) → Option (Fin k)
  | 0, _ => none
  | j + 1, ρ =>
    let rest := (findBestLeft L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).map
      (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let cur : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
    if colorCode L (ρ cur) = t ∧ rankInBlock L (ρ cur) < r then
      match rest with
      | none => some cur
      | some best =>
        if rankInBlock L (ρ best) ≤ rankInBlock L (ρ cur) then some cur else some best
    else rest

theorem findBestLeft_spec {c m : Nat} (L : Coloring c m) (t r : Nat) :
    ∀ {k : Nat} (ρ : Fin k → Fin m),
      match findBestLeft L t r ρ with
      | none => ∀ i : Fin k, colorCode L (ρ i) = t → ¬ (rankInBlock L (ρ i) < r)
      | some b =>
        colorCode L (ρ b) = t ∧ rankInBlock L (ρ b) < r ∧
        ∀ i : Fin k, colorCode L (ρ i) = t → rankInBlock L (ρ i) < r →
          rankInBlock L (ρ i) ≤ rankInBlock L (ρ b)
  | 0, _ => by intro i; exact Fin.elim0 i
  | j + 1, ρ => by
    have ih := findBestLeft_spec L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only [findBestLeft]
    cases hrec : findBestLeft L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | none =>
      rw [hrec] at ih
      by_cases hcur : colorCode L (ρ ⟨j, Nat.lt_succ_self j⟩) = t ∧ rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩) < r
      · simp only [hcur, Option.map_none]
        refine ⟨hcur.1, hcur.2, ?_⟩
        intro i hic hir
        by_cases hlt : i.val < j
        · exact absurd hir (ih ⟨i.val, hlt⟩ hic)
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; exact Nat.le_refl _
      · simp only [hcur, ↓reduceIte, Option.map_none]
        intro i hic hir
        by_cases hlt : i.val < j
        · exact ih ⟨i.val, hlt⟩ hic hir
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hic hir
          exact hcur ⟨hic, hir⟩
    | some b0 =>
      rw [hrec] at ih
      rcases ih with ⟨hb0c, hb0r, hb0max⟩
      by_cases hcur : colorCode L (ρ ⟨j, Nat.lt_succ_self j⟩) = t ∧ rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩) < r
      · simp only [hcur, Option.map_some]
        by_cases hcmp : rankInBlock L (ρ ⟨b0.val, Nat.lt_succ_of_lt b0.isLt⟩) ≤ rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩)
        · simp only [hcmp, ↓reduceIte]
          refine ⟨hcur.1, hcur.2, ?_⟩
          intro i hic hir
          by_cases hlt : i.val < j
          · exact Nat.le_trans (hb0max ⟨i.val, hlt⟩ hic hir) hcmp
          · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact Nat.le_refl _
        · simp only [hcmp, ↓reduceIte]
          refine ⟨hb0c, hb0r, ?_⟩
          intro i hic hir
          by_cases hlt : i.val < j
          · exact hb0max ⟨i.val, hlt⟩ hic hir
          · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; omega
      · simp only [hcur, ↓reduceIte, Option.map_some]
        refine ⟨hb0c, hb0r, ?_⟩
        intro i hic hir
        by_cases hlt : i.val < j
        · exact hb0max ⟨i.val, hlt⟩ hic hir
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hic hir
          exact absurd ⟨hic, hir⟩ hcur

/-- Constructive search for the closest right pebble of color `t` strictly above `r`. -/
def findBestRight {c m : Nat} (L : Coloring c m) (t r : Nat) :
    {k : Nat} → (Fin k → Fin m) → Option (Fin k)
  | 0, _ => none
  | j + 1, ρ =>
    let rest := (findBestRight L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).map
      (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let cur : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
    if colorCode L (ρ cur) = t ∧ r < rankInBlock L (ρ cur) then
      match rest with
      | none => some cur
      | some best =>
        if rankInBlock L (ρ cur) ≤ rankInBlock L (ρ best) then some cur else some best
    else rest

theorem findBestRight_spec {c m : Nat} (L : Coloring c m) (t r : Nat) :
    ∀ {k : Nat} (ρ : Fin k → Fin m),
      match findBestRight L t r ρ with
      | none => ∀ i : Fin k, colorCode L (ρ i) = t → ¬ (r < rankInBlock L (ρ i))
      | some b =>
        colorCode L (ρ b) = t ∧ r < rankInBlock L (ρ b) ∧
        ∀ i : Fin k, colorCode L (ρ i) = t → r < rankInBlock L (ρ i) →
          rankInBlock L (ρ b) ≤ rankInBlock L (ρ i)
  | 0, _ => by intro i; exact Fin.elim0 i
  | j + 1, ρ => by
    have ih := findBestRight_spec L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only [findBestRight]
    cases hrec : findBestRight L t r (fun i : Fin j => ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | none =>
      rw [hrec] at ih
      by_cases hcur : colorCode L (ρ ⟨j, Nat.lt_succ_self j⟩) = t ∧ r < rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩)
      · simp only [hcur, Option.map_none]
        refine ⟨hcur.1, hcur.2, ?_⟩
        intro i hic hir
        by_cases hlt : i.val < j
        · exact absurd hir (ih ⟨i.val, hlt⟩ hic)
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; exact Nat.le_refl _
      · simp only [hcur, ↓reduceIte, Option.map_none]
        intro i hic hir
        by_cases hlt : i.val < j
        · exact ih ⟨i.val, hlt⟩ hic hir
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hic hir
          exact hcur ⟨hic, hir⟩
    | some b0 =>
      rw [hrec] at ih
      rcases ih with ⟨hb0c, hb0r, hb0min⟩
      by_cases hcur : colorCode L (ρ ⟨j, Nat.lt_succ_self j⟩) = t ∧ r < rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩)
      · simp only [hcur, Option.map_some]
        by_cases hcmp : rankInBlock L (ρ ⟨j, Nat.lt_succ_self j⟩) ≤ rankInBlock L (ρ ⟨b0.val, Nat.lt_succ_of_lt b0.isLt⟩)
        · simp only [hcmp, ↓reduceIte]
          refine ⟨hcur.1, hcur.2, ?_⟩
          intro i hic hir
          by_cases hlt : i.val < j
          · exact Nat.le_trans hcmp (hb0min ⟨i.val, hlt⟩ hic hir)
          · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact Nat.le_refl _
        · simp only [hcmp, ↓reduceIte]
          refine ⟨hb0c, hb0r, ?_⟩
          intro i hic hir
          by_cases hlt : i.val < j
          · exact hb0min ⟨i.val, hlt⟩ hic hir
          · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; omega
      · simp only [hcur, ↓reduceIte, Option.map_some]
        refine ⟨hb0c, hb0r, ?_⟩
        intro i hic hir
        by_cases hlt : i.val < j
        · exact hb0min ⟨i.val, hlt⟩ hic hir
        · have heq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hic hir
          exact absurd ⟨hic, hir⟩ hcur

/-- Helper: build `EFMatch q` for `(extendEnv ρ₁ a, extendEnv ρ₂ b)`. -/
private theorem mk_extend_EFMatch {c m₁ m₂ k q : Nat}
    {L₁ : Coloring c m₁} {L₂ : Coloring c m₂}
    {ρ₁ : Fin k → Fin m₁} {ρ₂ : Fin k → Fin m₂}
    (M : EFMatch q L₁ L₂ ρ₁ ρ₂)
    (a : Fin m₁) (b : Fin m₂)
    (hcab : colorCode L₁ a = colorCode L₂ b)
    (heq_ab : ∀ i : Fin k, a = ρ₁ i ↔ b = ρ₂ i)
    (hlt_ab : ∀ i : Fin k, colorCode L₁ (ρ₁ i) = colorCode L₁ a →
      (rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ a ↔ rankInBlock L₂ (ρ₂ i) < rankInBlock L₂ b))
    (hgt_ab : ∀ i : Fin k, colorCode L₁ (ρ₁ i) = colorCode L₁ a →
      (rankInBlock L₁ a < rankInBlock L₁ (ρ₁ i) ↔ rankInBlock L₂ b < rankInBlock L₂ (ρ₂ i)))
    (hleft_ab : threshEq (2 ^ q - 1) (rankInBlock L₁ a) (rankInBlock L₂ b))
    (hright_ab : threshEq (2 ^ q - 1)
      (blockCount L₁ (colorCode L₁ a) - 1 - rankInBlock L₁ a)
      (blockCount L₂ (colorCode L₂ b) - 1 - rankInBlock L₂ b))
    (hgap_l : ∀ i : Fin k, colorCode L₁ (ρ₁ i) = colorCode L₁ a →
      rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ a →
      threshEq (2 ^ q - 1)
        (rankInBlock L₁ a - rankInBlock L₁ (ρ₁ i) - 1)
        (rankInBlock L₂ b - rankInBlock L₂ (ρ₂ i) - 1))
    (hgap_r : ∀ i : Fin k, colorCode L₁ (ρ₁ i) = colorCode L₁ a →
      rankInBlock L₁ a < rankInBlock L₁ (ρ₁ i) →
      threshEq (2 ^ q - 1)
        (rankInBlock L₁ (ρ₁ i) - rankInBlock L₁ a - 1)
        (rankInBlock L₂ (ρ₂ i) - rankInBlock L₂ b - 1)) :
    EFMatch q L₁ L₂ (extendEnv ρ₁ a) (extendEnv ρ₂ b) := by
  have hord_pair : ∀ (x₁ y₁ : Fin m₁) (x₂ y₂ : Fin m₂),
      colorCode L₁ x₁ = colorCode L₂ x₂ →
      colorCode L₁ y₁ = colorCode L₂ y₂ →
      (colorCode L₁ x₁ = colorCode L₁ y₁ →
        (rankInBlock L₁ x₁ < rankInBlock L₁ y₁ ↔ rankInBlock L₂ x₂ < rankInBlock L₂ y₂)) →
      (blockOrder L₁).lt x₁ y₁ = (blockOrder L₂).lt x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hcx hcy hrl
    dsimp [blockOrder]
    by_cases hltc : colorCode L₁ x₁ < colorCode L₁ y₁
    · have hltc2 : colorCode L₂ x₂ < colorCode L₂ y₂ := by omega
      simp [hltc, hltc2]
    · by_cases hgtc : colorCode L₁ y₁ < colorCode L₁ x₁
      · have hne1 : ¬ (colorCode L₁ x₁ = colorCode L₁ y₁) := by omega
        have hne2 : ¬ (colorCode L₂ x₂ = colorCode L₂ y₂) := by omega
        simp [hltc, hne1, hne2, show ¬ colorCode L₂ x₂ < colorCode L₂ y₂ by omega]
      · have heqc1 : colorCode L₁ x₁ = colorCode L₁ y₁ := by omega
        have heqc2 : colorCode L₂ x₂ = colorCode L₂ y₂ := by omega
        have h1 : x₁.val < y₁.val ↔ x₂.val < y₂.val := by
          rw [← rankInBlock_lt_iff L₁ heqc1, ← rankInBlock_lt_iff L₂ heqc2]
          exact hrl heqc1
        have hne1 : ¬ colorCode L₁ x₁ < colorCode L₁ y₁ := by omega
        have hne2 : ¬ colorCode L₂ x₂ < colorCode L₂ y₂ := by omega
        simp only [heqc1, heqc2, Nat.lt_irrefl, false_or, true_and]
        by_cases hv : x₁.val < y₁.val
        · have hv2 := h1.mp hv
          simp [hv, hv2]
        · have hv2 : ¬ x₂.val < y₂.val := fun h => hv (h1.mpr h)
          simp [hv, hv2]
  refine
    { hcount := M.hcount
      hcol := fun i => by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => exact hcab
        | succ i' => exact M.hcol ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
      hord := fun i j => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [extendEnv, (blockOrder L₁).irrefl, (blockOrder L₂).irrefl]
          | succ j' =>
            dsimp [extendEnv]
            exact hord_pair a (ρ₁ ⟨j', _⟩) b (ρ₂ ⟨j', _⟩) hcab (M.hcol _)
              (fun hc => hgt_ab _ hc.symm)
        | succ i' =>
          cases jv with
          | zero =>
            dsimp [extendEnv]
            exact hord_pair (ρ₁ ⟨i', _⟩) a (ρ₂ ⟨i', _⟩) b (M.hcol _) hcab
              (fun hc => hlt_ab _ hc)
          | succ j' => exact M.hord ⟨i', _⟩ ⟨j', _⟩
      heq := fun i j => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [extendEnv]
          | succ j' => exact heq_ab ⟨j', _⟩
        | succ i' =>
          cases jv with
          | zero =>
            dsimp [extendEnv]
            constructor
            · intro h; exact ((heq_ab ⟨i', _⟩).mp h.symm).symm
            · intro h; exact ((heq_ab ⟨i', _⟩).mpr h.symm).symm
          | succ j' => exact M.heq ⟨i', _⟩ ⟨j', _⟩
      hleft := fun i => by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => exact hleft_ab
        | succ i' => exact M.hleft ⟨i', _⟩
      hright := fun i => by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero => exact hright_ab
        | succ i' => exact M.hright ⟨i', _⟩
      hgap := fun i j hc hlt => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => dsimp [extendEnv] at hlt; omega
          | succ j' =>
            dsimp [extendEnv] at hc hlt ⊢
            exact hgap_r ⟨j', _⟩ hc.symm hlt
        | succ i' =>
          cases jv with
          | zero =>
            dsimp [extendEnv] at hc hlt ⊢
            exact hgap_l ⟨i', _⟩ hc hlt
          | succ j' => exact M.hgap ⟨i', _⟩ ⟨j', _⟩ hc hlt }

/-- **Main Back-and-Forth Step Lemma (Constructive):** Given `EFMatch (q + 1)` and any
choice `a : Fin m₁`, Duplicator constructively finds `b : Fin m₂` achieving `EFMatch q`. -/
theorem ef_step_forth {c m₁ m₂ k q : Nat}
    {L₁ : Coloring c m₁} {L₂ : Coloring c m₂}
    {ρ₁ : Fin k → Fin m₁} {ρ₂ : Fin k → Fin m₂}
    (M : EFMatch (q + 1) L₁ L₂ ρ₁ ρ₂) (a : Fin m₁) :
    ∃ b : Fin m₂, EFMatch q L₁ L₂ (extendEnv ρ₁ a) (extendEnv ρ₂ b) := by
  have Mw : EFMatch q L₁ L₂ ρ₁ ρ₂ := M.weaken (by omega)
  have hpow : 2 ^ (q + 1) - 1 = 2 * (2 ^ q - 1) + 1 := by
    have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  cases hpeb : findEqPebble ρ₁ a with
  | some p =>
    have hpa : ρ₁ p = a := findEqPebble_some ρ₁ a p hpeb
    refine ⟨ρ₂ p, ?_⟩
    subst hpa
    exact mk_extend_EFMatch Mw (ρ₁ p) (ρ₂ p) (Mw.hcol p)
      (fun i => Mw.heq p i)
      (fun i hc => Mw.rank_lt_iff hc)
      (fun i hc => Mw.rank_lt_iff hc.symm)
      (Mw.hleft p) (Mw.hright p)
      (fun i hc hlt => Mw.hgap i p hc hlt)
      (fun i hc hlt => Mw.hgap p i hc.symm hlt)
  | none =>
    have hfresh : ∀ i : Fin k, ρ₁ i ≠ a := findEqPebble_none ρ₁ a hpeb
    let t := colorCode L₁ a
    let r₁ := rankInBlock L₁ a
    have ht_lt : t < 2 ^ c := colorCode_lt L₁ a
    have hr1_lt : r₁ < blockCount L₁ t := rankInBlock_lt_blockCount L₁ a
    have hLspec := findBestLeft_spec L₁ t r₁ ρ₁
    have hRspec := findBestRight_spec L₁ t r₁ ρ₁
    have htarget :
        ∃ r₂ : Nat,
          r₂ < blockCount L₂ t ∧
          (∀ i : Fin k, colorCode L₁ (ρ₁ i) = t →
            (rankInBlock L₁ (ρ₁ i) < r₁ ↔ rankInBlock L₂ (ρ₂ i) < r₂)) ∧
          (∀ i : Fin k, colorCode L₁ (ρ₁ i) = t →
            (r₁ < rankInBlock L₁ (ρ₁ i) ↔ r₂ < rankInBlock L₂ (ρ₂ i))) ∧
          threshEq (2 ^ q - 1) r₁ r₂ ∧
          threshEq (2 ^ q - 1) (blockCount L₁ t - 1 - r₁) (blockCount L₂ t - 1 - r₂) ∧
          (∀ i : Fin k, colorCode L₁ (ρ₁ i) = t → rankInBlock L₁ (ρ₁ i) < r₁ →
            threshEq (2 ^ q - 1) (r₁ - rankInBlock L₁ (ρ₁ i) - 1) (r₂ - rankInBlock L₂ (ρ₂ i) - 1)) ∧
          (∀ i : Fin k, colorCode L₁ (ρ₁ i) = t → r₁ < rankInBlock L₁ (ρ₁ i) →
            threshEq (2 ^ q - 1) (rankInBlock L₁ (ρ₁ i) - r₁ - 1) (rankInBlock L₂ (ρ₂ i) - r₂ - 1)) := by
      cases hL : findBestLeft L₁ t r₁ ρ₁ with
      | none =>
        rw [hL] at hLspec
        cases hR : findBestRight L₁ t r₁ ρ₁ with
        | none =>
          rw [hR] at hRspec
          have hg := M.hcount t ht_lt
          rw [hpow] at hg
          obtain ⟨r₂, hr2_lt, hthL, hthR⟩ := threshEq_split hg hr1_lt
          refine ⟨r₂, hr2_lt, ?_, ?_, hthL, hthR, ?_, ?_⟩
          · intro i hic; exfalso
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have h1 := hLspec i hic; have h2 := hRspec i hic; omega
          · intro i hic; exfalso
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have h1 := hLspec i hic; have h2 := hRspec i hic; omega
          · intro i hic hlt; exact absurd hlt (hLspec i hic)
          · intro i hic hlt; exact absurd hlt (hRspec i hic)
        | some iR =>
          rw [hR] at hRspec
          rcases hRspec with ⟨hiRc, hiRr, hiRmin⟩
          have hg := M.hleft iR
          rw [hpow] at hg
          obtain ⟨r₂, hr2_lt, hthL, hthR⟩ := threshEq_split hg hiRr
          have hiR2_lt : rankInBlock L₂ (ρ₂ iR) < blockCount L₂ t := by
            have := rankInBlock_lt_blockCount L₂ (ρ₂ iR)
            rwa [← M.hcol iR, hiRc] at this
          have hright_tot : threshEq (2 ^ q - 1) (blockCount L₁ t - 1 - r₁) (blockCount L₂ t - 1 - r₂) := by
            have h1 : blockCount L₁ t - 1 - r₁ =
                (rankInBlock L₁ (ρ₁ iR) - 1 - r₁) + (1 + (blockCount L₁ t - 1 - rankInBlock L₁ (ρ₁ iR))) := by
              have := rankInBlock_lt_blockCount L₁ (ρ₁ iR)
              rw [hiRc] at this; omega
            have h2 : blockCount L₂ t - 1 - r₂ =
                (rankInBlock L₂ (ρ₂ iR) - 1 - r₂) + (1 + (blockCount L₂ t - 1 - rankInBlock L₂ (ρ₂ iR))) := by
              omega
            rw [h1, h2]
            have hwr := Mw.hright iR
            rw [← M.hcol iR, hiRc] at hwr
            exact threshEq_add hthR (threshEq_add rfl hwr)
          refine ⟨r₂, by omega, ?_, ?_, hthL, hright_tot, ?_, ?_⟩
          · intro i hic
            have hnoL := hLspec i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have hi_gt : r₁ < rankInBlock L₁ (ρ₁ i) := by omega
            have hiR_le : rankInBlock L₁ (ρ₁ iR) ≤ rankInBlock L₁ (ρ₁ i) := hiRmin i hic hi_gt
            have hiR2_le : rankInBlock L₂ (ρ₂ iR) ≤ rankInBlock L₂ (ρ₂ i) := by
              by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
              · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
                have := (M.heq iR i).mp this
                rw [this]; exact Nat.le_refl _
              · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp (by omega)
                omega
            omega
          · intro i hic
            have hnoL := hLspec i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have hi_gt : r₁ < rankInBlock L₁ (ρ₁ i) := by omega
            have hiR_le : rankInBlock L₁ (ρ₁ iR) ≤ rankInBlock L₁ (ρ₁ i) := hiRmin i hic hi_gt
            have hiR2_le : rankInBlock L₂ (ρ₂ iR) ≤ rankInBlock L₂ (ρ₂ i) := by
              by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
              · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
                have := (M.heq iR i).mp this
                rw [this]; exact Nat.le_refl _
              · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp (by omega)
                omega
            omega
          · intro i hic hlt; exact absurd hlt (hLspec i hic)
          · intro i hic hgt
            have hiR_le := hiRmin i hic hgt
            by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
            · have hpeq := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
              have hpeq2 := (M.heq iR i).mp hpeq
              rw [← hpeq, ← hpeq2]
              have s1 : rankInBlock L₁ (ρ₁ iR) - r₁ - 1 = rankInBlock L₁ (ρ₁ iR) - 1 - r₁ := by omega
              have s2 : rankInBlock L₂ (ρ₂ iR) - r₂ - 1 = rankInBlock L₂ (ρ₂ iR) - 1 - r₂ := by omega
              rw [s1, s2]; exact hthR
            · have hlt1 : rankInBlock L₁ (ρ₁ iR) < rankInBlock L₁ (ρ₁ i) := by omega
              have hlt2 := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp hlt1
              have hgap_i := Mw.hgap iR i (by omega) hlt1
              have s1 : rankInBlock L₁ (ρ₁ i) - r₁ - 1 =
                  (rankInBlock L₁ (ρ₁ iR) - 1 - r₁) + (1 + (rankInBlock L₁ (ρ₁ i) - rankInBlock L₁ (ρ₁ iR) - 1)) := by omega
              have s2 : rankInBlock L₂ (ρ₂ i) - r₂ - 1 =
                  (rankInBlock L₂ (ρ₂ iR) - 1 - r₂) + (1 + (rankInBlock L₂ (ρ₂ i) - rankInBlock L₂ (ρ₂ iR) - 1)) := by omega
              rw [s1, s2]
              exact threshEq_add hthR (threshEq_add rfl hgap_i)
      | some iL =>
        rw [hL] at hLspec
        rcases hLspec with ⟨hiLc, hiLr, hiLmax⟩
        have hiL2_lt : rankInBlock L₂ (ρ₂ iL) < blockCount L₂ t := by
          have := rankInBlock_lt_blockCount L₂ (ρ₂ iL)
          rwa [← M.hcol iL, hiLc] at this
        cases hR : findBestRight L₁ t r₁ ρ₁ with
        | none =>
          rw [hR] at hRspec
          have hg := M.hright iL
          rw [← M.hcol iL, hiLc, hpow] at hg
          let d₁ := r₁ - rankInBlock L₁ (ρ₁ iL) - 1
          have hd1_lt : d₁ < blockCount L₁ t - 1 - rankInBlock L₁ (ρ₁ iL) := by dsimp [d₁]; omega
          obtain ⟨d₂, hd2_lt, hthL, hthR⟩ := threshEq_split hg hd1_lt
          let r₂ := rankInBlock L₂ (ρ₂ iL) + 1 + d₂
          have hleft_tot : threshEq (2 ^ q - 1) r₁ r₂ := by
            have s1 : r₁ = rankInBlock L₁ (ρ₁ iL) + (1 + d₁) := by dsimp [d₁]; omega
            have s2 : r₂ = rankInBlock L₂ (ρ₂ iL) + (1 + d₂) := by dsimp [r₂]; omega
            rw [s1, s2]
            exact threshEq_add (Mw.hleft iL) (threshEq_add rfl hthL)
          have hright_tot : threshEq (2 ^ q - 1) (blockCount L₁ t - 1 - r₁) (blockCount L₂ t - 1 - r₂) := by
            have s1 : blockCount L₁ t - 1 - r₁ = (blockCount L₁ t - 1 - rankInBlock L₁ (ρ₁ iL)) - 1 - d₁ := by
              dsimp [d₁]; omega
            have s2 : blockCount L₂ t - 1 - r₂ = (blockCount L₂ t - 1 - rankInBlock L₂ (ρ₂ iL)) - 1 - d₂ := by
              dsimp [r₂]; omega
            rw [s1, s2]; exact hthR
          refine ⟨r₂, by dsimp [r₂]; omega, ?_, ?_, hleft_tot, hright_tot, ?_, ?_⟩
          · intro i hic
            have hnoR := hRspec i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have hi_lt : rankInBlock L₁ (ρ₁ i) < r₁ := by omega
            have hiL_ge : rankInBlock L₁ (ρ₁ i) ≤ rankInBlock L₁ (ρ₁ iL) := hiLmax i hic hi_lt
            have hiL2_ge : rankInBlock L₂ (ρ₂ i) ≤ rankInBlock L₂ (ρ₂ iL) := by
              by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
              · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
                have := (M.heq i iL).mp this
                rw [this]; exact Nat.le_refl _
              · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp (by omega)
                omega
            dsimp [r₂]; omega
          · intro i hic
            have hnoR := hRspec i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            have hi_lt : rankInBlock L₁ (ρ₁ i) < r₁ := by omega
            have hiL_ge : rankInBlock L₁ (ρ₁ i) ≤ rankInBlock L₁ (ρ₁ iL) := hiLmax i hic hi_lt
            have hiL2_ge : rankInBlock L₂ (ρ₂ i) ≤ rankInBlock L₂ (ρ₂ iL) := by
              by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
              · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
                have := (M.heq i iL).mp this
                rw [this]; exact Nat.le_refl _
              · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp (by omega)
                omega
            dsimp [r₂]; omega
          · intro i hic hlt
            have hiL_ge := hiLmax i hic hlt
            by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
            · have hpeq := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
              have hpeq2 := (M.heq i iL).mp hpeq
              rw [hpeq, hpeq2]
              have s2 : r₂ - rankInBlock L₂ (ρ₂ iL) - 1 = d₂ := by dsimp [r₂]; omega
              rw [s2]; exact hthL
            · have hlt1 : rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ (ρ₁ iL) := by omega
              have hlt2 := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp hlt1
              have hgap_i := Mw.hgap i iL (by omega) hlt1
              have s1 : r₁ - rankInBlock L₁ (ρ₁ i) - 1 =
                  (rankInBlock L₁ (ρ₁ iL) - rankInBlock L₁ (ρ₁ i) - 1) + (1 + d₁) := by dsimp [d₁]; omega
              have s2 : r₂ - rankInBlock L₂ (ρ₂ i) - 1 =
                  (rankInBlock L₂ (ρ₂ iL) - rankInBlock L₂ (ρ₂ i) - 1) + (1 + d₂) := by dsimp [r₂]; omega
              rw [s1, s2]
              exact threshEq_add hgap_i (threshEq_add rfl hthL)
          · intro i hic hgt; exact absurd hgt (hRspec i hic)
        | some iR =>
          rw [hR] at hRspec
          rcases hRspec with ⟨hiRc, hiRr, hiRmin⟩
          have hcLR : colorCode L₁ (ρ₁ iL) = colorCode L₁ (ρ₁ iR) := by omega
          have hltLR1 : rankInBlock L₁ (ρ₁ iL) < rankInBlock L₁ (ρ₁ iR) := by omega
          have hltLR2 : rankInBlock L₂ (ρ₂ iL) < rankInBlock L₂ (ρ₂ iR) :=
            (M.rank_lt_iff hcLR).mp hltLR1
          have hiR2_lt : rankInBlock L₂ (ρ₂ iR) < blockCount L₂ t := by
            have := rankInBlock_lt_blockCount L₂ (ρ₂ iR)
            rwa [← M.hcol iR, hiRc] at this
          have hg := M.hgap iL iR hcLR hltLR1
          rw [hpow] at hg
          let d₁ := r₁ - rankInBlock L₁ (ρ₁ iL) - 1
          have hd1_lt : d₁ < rankInBlock L₁ (ρ₁ iR) - rankInBlock L₁ (ρ₁ iL) - 1 := by dsimp [d₁]; omega
          obtain ⟨d₂, hd2_lt, hthL, hthR⟩ := threshEq_split hg hd1_lt
          let r₂ := rankInBlock L₂ (ρ₂ iL) + 1 + d₂
          have hleft_tot : threshEq (2 ^ q - 1) r₁ r₂ := by
            have s1 : r₁ = rankInBlock L₁ (ρ₁ iL) + (1 + d₁) := by dsimp [d₁]; omega
            have s2 : r₂ = rankInBlock L₂ (ρ₂ iL) + (1 + d₂) := by dsimp [r₂]; omega
            rw [s1, s2]
            exact threshEq_add (Mw.hleft iL) (threshEq_add rfl hthL)
          have hright_tot : threshEq (2 ^ q - 1) (blockCount L₁ t - 1 - r₁) (blockCount L₂ t - 1 - r₂) := by
            have s1 : blockCount L₁ t - 1 - r₁ =
                ((rankInBlock L₁ (ρ₁ iR) - rankInBlock L₁ (ρ₁ iL) - 1) - 1 - d₁) +
                (1 + (blockCount L₁ t - 1 - rankInBlock L₁ (ρ₁ iR))) := by
              have := rankInBlock_lt_blockCount L₁ (ρ₁ iR)
              rw [hiRc] at this; dsimp [d₁]; omega
            have s2 : blockCount L₂ t - 1 - r₂ =
                ((rankInBlock L₂ (ρ₂ iR) - rankInBlock L₂ (ρ₂ iL) - 1) - 1 - d₂) +
                (1 + (blockCount L₂ t - 1 - rankInBlock L₂ (ρ₂ iR))) := by
              dsimp [r₂]; omega
            rw [s1, s2]
            have hwr := Mw.hright iR
            rw [← M.hcol iR, hiRc] at hwr
            exact threshEq_add hthR (threshEq_add rfl hwr)
          refine ⟨r₂, by dsimp [r₂]; omega, ?_, ?_, hleft_tot, hright_tot, ?_, ?_⟩
          · intro i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            by_cases hilt : rankInBlock L₁ (ρ₁ i) < r₁
            · have hiL_ge := hiLmax i hic hilt
              have hiL2_ge : rankInBlock L₂ (ρ₂ i) ≤ rankInBlock L₂ (ρ₂ iL) := by
                by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
                · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
                  have := (M.heq i iL).mp this
                  rw [this]; exact Nat.le_refl _
                · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp (by omega)
                  omega
              dsimp [r₂]; omega
            · have higt : r₁ < rankInBlock L₁ (ρ₁ i) := by omega
              have hiR_le := hiRmin i hic higt
              have hiR2_le : rankInBlock L₂ (ρ₂ iR) ≤ rankInBlock L₂ (ρ₂ i) := by
                by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
                · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
                  have := (M.heq iR i).mp this
                  rw [this]; exact Nat.le_refl _
                · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp (by omega)
                  omega
              dsimp [r₂]; omega
          · intro i hic
            have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun h => hfresh i ((rankInBlock_eq_iff L₁ hic).mp h)
            by_cases hilt : rankInBlock L₁ (ρ₁ i) < r₁
            · have hiL_ge := hiLmax i hic hilt
              have hiL2_ge : rankInBlock L₂ (ρ₂ i) ≤ rankInBlock L₂ (ρ₂ iL) := by
                by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
                · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
                  have := (M.heq i iL).mp this
                  rw [this]; exact Nat.le_refl _
                · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp (by omega)
                  omega
              dsimp [r₂]; omega
            · have higt : r₁ < rankInBlock L₁ (ρ₁ i) := by omega
              have hiR_le := hiRmin i hic higt
              have hiR2_le : rankInBlock L₂ (ρ₂ iR) ≤ rankInBlock L₂ (ρ₂ i) := by
                by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
                · have := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
                  have := (M.heq iR i).mp this
                  rw [this]; exact Nat.le_refl _
                · have := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp (by omega)
                  omega
              dsimp [r₂]; omega
          · intro i hic hlt
            have hiL_ge := hiLmax i hic hlt
            by_cases heqi : rankInBlock L₁ (ρ₁ i) = rankInBlock L₁ (ρ₁ iL)
            · have hpeq := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp heqi
              have hpeq2 := (M.heq i iL).mp hpeq
              rw [hpeq, hpeq2]
              have s2 : r₂ - rankInBlock L₂ (ρ₂ iL) - 1 = d₂ := by dsimp [r₂]; omega
              rw [s2]; exact hthL
            · have hlt1 : rankInBlock L₁ (ρ₁ i) < rankInBlock L₁ (ρ₁ iL) := by omega
              have hlt2 := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ i) = colorCode L₁ (ρ₁ iL))).mp hlt1
              have hgap_i := Mw.hgap i iL (by omega) hlt1
              have s1 : r₁ - rankInBlock L₁ (ρ₁ i) - 1 =
                  (rankInBlock L₁ (ρ₁ iL) - rankInBlock L₁ (ρ₁ i) - 1) + (1 + d₁) := by dsimp [d₁]; omega
              have s2 : r₂ - rankInBlock L₂ (ρ₂ i) - 1 =
                  (rankInBlock L₂ (ρ₂ iL) - rankInBlock L₂ (ρ₂ i) - 1) + (1 + d₂) := by dsimp [r₂]; omega
              rw [s1, s2]
              exact threshEq_add hgap_i (threshEq_add rfl hthL)
          · intro i hic hgt
            have hiR_le := hiRmin i hic hgt
            by_cases heqi : rankInBlock L₁ (ρ₁ iR) = rankInBlock L₁ (ρ₁ i)
            · have hpeq := (rankInBlock_eq_iff L₁ (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp heqi
              have hpeq2 := (M.heq iR i).mp hpeq
              rw [← hpeq, ← hpeq2]
              have s1 : rankInBlock L₁ (ρ₁ iR) - r₁ - 1 =
                  (rankInBlock L₁ (ρ₁ iR) - rankInBlock L₁ (ρ₁ iL) - 1) - 1 - d₁ := by dsimp [d₁]; omega
              have s2 : rankInBlock L₂ (ρ₂ iR) - r₂ - 1 =
                  (rankInBlock L₂ (ρ₂ iR) - rankInBlock L₂ (ρ₂ iL) - 1) - 1 - d₂ := by dsimp [r₂]; omega
              rw [s1, s2]; exact hthR
            · have hlt1 : rankInBlock L₁ (ρ₁ iR) < rankInBlock L₁ (ρ₁ i) := by omega
              have hlt2 := (M.rank_lt_iff (by omega : colorCode L₁ (ρ₁ iR) = colorCode L₁ (ρ₁ i))).mp hlt1
              have hgap_i := Mw.hgap iR i (by omega) hlt1
              have s1 : rankInBlock L₁ (ρ₁ i) - r₁ - 1 =
                  ((rankInBlock L₁ (ρ₁ iR) - rankInBlock L₁ (ρ₁ iL) - 1) - 1 - d₁) +
                  (1 + (rankInBlock L₁ (ρ₁ i) - rankInBlock L₁ (ρ₁ iR) - 1)) := by dsimp [d₁]; omega
              have s2 : rankInBlock L₂ (ρ₂ i) - r₂ - 1 =
                  ((rankInBlock L₂ (ρ₂ iR) - rankInBlock L₂ (ρ₂ iL) - 1) - 1 - d₂) +
                  (1 + (rankInBlock L₂ (ρ₂ i) - rankInBlock L₂ (ρ₂ iR) - 1)) := by dsimp [r₂]; omega
              rw [s1, s2]
              exact threshEq_add hthR (threshEq_add rfl hgap_i)
    obtain ⟨r₂, hr2_lt, hlt_iff, hgt_iff, hthL, hthR, hgl, hgr⟩ := htarget
    obtain ⟨b, hbc, hbr⟩ := exists_of_rank L₂ t r₂ hr2_lt
    refine ⟨b, mk_extend_EFMatch Mw a b hbc.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro i
      constructor
      · intro h; exact absurd h.symm (hfresh i)
      · intro h
        have hic2 : colorCode L₂ (ρ₂ i) = t := by rw [← h, hbc]
        have hic1 : colorCode L₁ (ρ₁ i) = t := by rw [M.hcol i, hic2]
        have hrb : rankInBlock L₂ (ρ₂ i) = r₂ := by rw [← h, hbr]
        have h1 := hlt_iff i hic1
        have h2 := hgt_iff i hic1
        have hne : rankInBlock L₁ (ρ₁ i) ≠ r₁ := fun he =>
          hfresh i ((rankInBlock_eq_iff L₁ hic1).mp he)
        omega
    · intro i hc; rw [hbr]; exact hlt_iff i hc
    · intro i hc; rw [hbr]; exact hgt_iff i hc
    · rw [hbr]; exact hthL
    · rw [hbc, hbr]; exact hthR
    · intro i hc hlt; rw [hbr]; exact hgl i hc hlt
    · intro i hc hgt; rw [hbr]; exact hgr i hc hgt

/-- **Theorem B2 (Constructive Ehrenfeucht-Fraisse Soundness):**
If `(ρ₁, ρ₂)` satisfies `EFMatch q L₁ L₂`, then every `OrderedFormula` of quantifier
rank `≤ q` evaluates identically on `(L₁, blockOrder L₁, ρ₁)` and `(L₂, blockOrder L₂, ρ₂)`. -/
theorem ef_formula_sound {c m₁ m₂ : Nat}
    (L₁ : Coloring c m₁) (L₂ : Coloring c m₂) :
    ∀ {k : Nat} (φ : OrderedFormula c k) (q : Nat)
      (ρ₁ : Fin k → Fin m₁) (ρ₂ : Fin k → Fin m₂),
      φ.qrank ≤ q →
      EFMatch q L₁ L₂ ρ₁ ρ₂ →
      (φ.eval L₁ (blockOrder L₁) ρ₁ ↔ φ.eval L₂ (blockOrder L₂) ρ₂) := by
  intro k φ
  induction φ with
  | bot => intro _ _ _ _ _; exact Iff.rfl
  | eq x y =>
    intro _ ρ₁ ρ₂ _ M
    exact M.heq x y
  | col i x =>
    intro _ ρ₁ ρ₂ _ M
    dsimp [OrderedFormula.eval]
    have hc := (colorCode_eq_iff L₁ L₂ (ρ₁ x) (ρ₂ x)).mp (M.hcol x) i
    rw [hc]
  | lt x y =>
    intro _ ρ₁ ρ₂ _ M
    dsimp [OrderedFormula.eval]
    rw [M.hord x y]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro q ρ₁ ρ₂ hq M
    dsimp [OrderedFormula.qrank] at hq
    dsimp [OrderedFormula.eval]
    rw [ih₁ q ρ₁ ρ₂ (by omega) M, ih₂ q ρ₁ ρ₂ (by omega) M]
  | ex φ ih =>
    intro q ρ₁ ρ₂ hq M
    dsimp [OrderedFormula.qrank] at hq
    cases q with
    | zero => omega
    | succ q' =>
      dsimp [OrderedFormula.eval]
      constructor
      · intro ⟨a, ha⟩
        obtain ⟨b, M'⟩ := ef_step_forth M a
        exact ⟨b, (ih q' (extendEnv ρ₁ a) (extendEnv ρ₂ b) (by omega) M').mp ha⟩
      · intro ⟨b, hb⟩
        obtain ⟨a, M'⟩ := ef_step_forth M.symm b
        exact ⟨a, (ih q' (extendEnv ρ₁ a) (extendEnv ρ₂ b) (by omega) M'.symm).mpr hb⟩

/-- **Sentence-level Corollary (Threshold Profile Invariance):**
If two `c`-colored finite graphs have the same `(2^(φ.qrank) - 1)`-threshold multiplicity
for every color type `t < 2^c`, then they agree on `φ` under their canonical block orders. -/
theorem ef_sentence_threshold_invariant {c m₁ m₂ : Nat}
    (L₁ : Coloring c m₁) (L₂ : Coloring c m₂)
    (φ : OrderedSentence c)
    (hprof : ∀ t : Nat, t < 2 ^ c →
      threshEq (2 ^ φ.qrank - 1) (blockCount L₁ t) (blockCount L₂ t)) :
    OrderedSentence.eval L₁ (blockOrder L₁) φ ↔
    OrderedSentence.eval L₂ (blockOrder L₂) φ := by
  have M0 : EFMatch φ.qrank L₁ L₂ emptyEnv emptyEnv :=
    { hcount := hprof
      hcol := fun i => Fin.elim0 i
      hord := fun i => Fin.elim0 i
      heq := fun i => Fin.elim0 i
      hleft := fun i => Fin.elim0 i
      hright := fun i => Fin.elim0 i
      hgap := fun i => Fin.elim0 i }
  exact ef_formula_sound L₁ L₂ φ φ.qrank emptyEnv emptyEnv (Nat.le_refl _) M0

end LTSErrataCollapse.EF
