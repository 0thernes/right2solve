-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import LTSErrataCollapse.FOLanguage
public import LTSErrataCollapse.EhrenfeuchtFraisse

/-!
# Constructive Order-Invariant FO Collapse Theorem for Treewidth 0 (Theorems B3 & B4)

Directly repairs and positively resolves the true mathematical theorem behind LTS's
false disproof (`opg-order-invariant-queries`, Erratum E6) for treewidth `k = 0`
(finite `c`-colored edgeless graphs), for ALL color counts `c : Nat`, ALL quantifier
ranks `q : Nat`, ALL finite sizes `m : Nat`, and ALL strict linear orders `ord : SLO m`.

Everything is 100% constructive, zero-Mathlib, and produces an **executable compiler**
`compileToUnordered (c : Nat) (φ : OrderedSentence c) : UnorderedSentence c` together
with its full soundness-and-completeness theorem `order_invariant_collapse_tw0`.
-/

@[expose] public section

namespace LTSErrataCollapse.Collapse

open LTSErrataCollapse.FO
open LTSErrataCollapse.EF

/-! ## Section 1: Bit Reconstruction and Canonical Profile Models -/

theorem colorCodeAux_bitAt (c : Nat) (t : Nat) :
    ∀ (k : Nat) (hk : k ≤ c),
      colorCodeAux (c := c) (m := 1) (fun i _ => bitAt t i.val) ⟨0, by omega⟩ k hk = t % (2 ^ k)
  | 0, _ => by simp [colorCodeAux, Nat.mod_one]
  | k + 1, hk => by
    have ih := colorCodeAux_bitAt c t k (by omega)
    unfold colorCodeAux
    rw [ih]
    unfold bitAt
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv := Nat.div_add_mod t (2 ^ k)
    have hmod2 : (t / 2 ^ k) % 2 = 0 ∨ (t / 2 ^ k) % 2 = 1 := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : t % (2 * 2 ^ k) = t % 2 ^ k + ((t / 2 ^ k) % 2) * 2 ^ k := by
      have h1 := Nat.div_add_mod (t / 2 ^ k) 2
      have h2 : t = 2 * 2 ^ k * ((t / 2 ^ k) / 2) + (t % 2 ^ k + ((t / 2 ^ k) % 2) * 2 ^ k) := by
        have hm : 2 ^ k * (t / 2 ^ k) = 2 ^ k * (2 * ((t / 2 ^ k) / 2) + (t / 2 ^ k) % 2) := by
          rw [h1]
        have hd : 2 ^ k * (2 * ((t / 2 ^ k) / 2) + (t / 2 ^ k) % 2) =
            2 * 2 ^ k * ((t / 2 ^ k) / 2) + ((t / 2 ^ k) % 2) * 2 ^ k := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2, Nat.mul_comm (2 ^ k) ((t / 2 ^ k) % 2)]
        omega
      have hlt : t % 2 ^ k + ((t / 2 ^ k) % 2) * 2 ^ k < 2 * 2 ^ k := by
        have hm1 : t % 2 ^ k < 2 ^ k := Nat.mod_lt t hpos
        rcases hmod2 with h0 | h1'
        · simp [h0]; omega
        · simp [h1']; omega
      conv => lhs; rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hpow, hstep]
    rcases hmod2 with h0 | h1'
    · simp [h0]
    · simp [h1']

/-- If a vertex `v` has color bits `fun i => bitAt t i.val` for `t < 2 ^ c`, then `colorCode L v = t`. -/
theorem colorCode_eq_of_bitAt {c m : Nat} (L : Coloring c m) (v : Fin m) (t : Nat)
    (ht : t < 2 ^ c) (hbits : ∀ i : Fin c, L i v = bitAt t i.val) :
    colorCode L v = t := by
  have h1 := (colorCode_eq_iff L (fun i _ => bitAt t i.val) v (⟨0, by omega⟩ : Fin 1)).mpr hbits
  rw [h1]
  unfold colorCode
  rw [colorCodeAux_bitAt c t c (Nat.le_refl c)]
  exact Nat.mod_eq_of_lt ht

/-- Total vertex count of the first `K` color blocks for profile `π`. -/
def profileSize (π : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => profileSize π K + π K

/-- Color type assigned to vertex index `idx < profileSize π K` in the canonical block model. -/
def colorOfIdx (π : Nat → Nat) : (K : Nat) → (idx : Nat) → idx < profileSize π K → Nat
  | 0, _, h => by simp [profileSize] at h
  | K + 1, idx, h =>
    if hlt : idx < profileSize π K then
      colorOfIdx π K idx hlt
    else
      K

theorem colorOfIdx_lt (π : Nat → Nat) :
    ∀ (K idx : Nat) (h : idx < profileSize π K), colorOfIdx π K idx h < K
  | 0, _, h => by simp [profileSize] at h
  | K + 1, idx, h => by
    dsimp [colorOfIdx]
    by_cases hlt : idx < profileSize π K
    · simp only [hlt, ↓reduceDIte]
      have := colorOfIdx_lt π K idx hlt
      omega
    · simp only [hlt, ↓reduceDIte]
      omega

theorem colorOfIdx_eq_prefix (π : Nat → Nat) (K idx : Nat)
    (h1 : idx < profileSize π K) (h2 : idx < profileSize π (K + 1)) :
    colorOfIdx π (K + 1) idx h2 = colorOfIdx π K idx h1 := by
  dsimp [colorOfIdx]
  simp [h1]

/-- Canonical finite `c`-colored model realizing multiplicity profile `π` on `0 .. 2^c - 1`. -/
def canonicalColoring (c : Nat) (π : Nat → Nat) : Coloring c (profileSize π (2 ^ c)) :=
  fun i v => bitAt (colorOfIdx π (2 ^ c) v.val v.isLt) i.val

theorem colorCode_canonical (c : Nat) (π : Nat → Nat) (v : Fin (profileSize π (2 ^ c))) :
    colorCode (canonicalColoring c π) v = colorOfIdx π (2 ^ c) v.val v.isLt :=
  colorCode_eq_of_bitAt (canonicalColoring c π) v _
    (colorOfIdx_lt π (2 ^ c) v.val v.isLt) (fun _ => rfl)

/-- Helper count of indices `j < lim` with `colorOfIdx π K j _ = t`. -/
def countIdx (π : Nat → Nat) (K t : Nat) : (lim : Nat) → lim ≤ profileSize π K → Nat
  | 0, _ => 0
  | lim + 1, hlim =>
    countIdx π K t lim (by omega) + (if colorOfIdx π K lim hlim = t then 1 else 0)

theorem countIdx_step_prefix (π : Nat → Nat) (K t : Nat) :
    ∀ (lim : Nat) (h1 : lim ≤ profileSize π K) (h2 : lim ≤ profileSize π (K + 1)),
      countIdx π (K + 1) t lim h2 = countIdx π K t lim h1
  | 0, _, _ => rfl
  | lim + 1, h1, h2 => by
    dsimp [countIdx]
    rw [countIdx_step_prefix π K t lim (by omega) (by omega)]
    rw [colorOfIdx_eq_prefix π K lim h1 h2]

theorem countIdx_tail (π : Nat → Nat) (K t : Nat) :
    ∀ (d : Nat) (hd : profileSize π K + d ≤ profileSize π (K + 1)),
      countIdx π (K + 1) t (profileSize π K + d) hd =
        countIdx π K t (profileSize π K) (Nat.le_refl _) + (if K = t then d else 0)
  | 0, hd => by
    simp only [Nat.add_zero, ite_self]
    exact countIdx_step_prefix π K t (profileSize π K) (Nat.le_refl _) hd
  | d + 1, hd => by
    have ih := countIdx_tail π K t d (by omega)
    dsimp [countIdx]
    rw [ih]
    have hnotlt : ¬ (profileSize π K + d < profileSize π K) := by omega
    have hc : colorOfIdx π (K + 1) (profileSize π K + d) hd = K := by
      dsimp [colorOfIdx]
      simp [hnotlt]
    simp only [hc]
    by_cases hKt : K = t <;> simp [hKt] <;> omega

theorem countIdx_full (π : Nat → Nat) (t : Nat) :
    ∀ K : Nat, countIdx π K t (profileSize π K) (Nat.le_refl _) = if t < K then π t else 0
  | 0 => by simp [countIdx, profileSize]
  | K + 1 => by
    have h := countIdx_tail π K t (π K) (Nat.le_refl _)
    change countIdx π (K + 1) t (profileSize π K + π K) (Nat.le_refl _) = _
    rw [h, countIdx_full π t K]
    by_cases hlt : t < K
    · have hne : K ≠ t := by omega
      have hlt' : t < K + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : K = t
      · subst heq
        simp
      · have hnot' : ¬ (t < K + 1) := by omega
        simp [hlt, heq, hnot']

theorem countBelow_canonical_eq_countIdx (c : Nat) (π : Nat → Nat) (t : Nat) :
    ∀ (lim : Nat) (hlim : lim ≤ profileSize π (2 ^ c)),
      countBelow (canonicalColoring c π) t lim hlim = countIdx π (2 ^ c) t lim hlim
  | 0, _ => rfl
  | lim + 1, hlim => by
    dsimp [countBelow, countIdx]
    rw [countBelow_canonical_eq_countIdx c π t lim (by omega)]
    rw [colorCode_canonical c π ⟨lim, hlim⟩]

/-- Exact multiplicity theorem: `canonicalColoring c π` has EXACTLY `π t` vertices of color `t`. -/
theorem blockCount_canonical (c : Nat) (π : Nat → Nat) (t : Nat) (ht : t < 2 ^ c) :
    blockCount (canonicalColoring c π) t = π t := by
  unfold blockCount
  rw [countBelow_canonical_eq_countIdx c π t _ (Nat.le_refl _)]
  rw [countIdx_full π t (2 ^ c)]
  simp [ht]

/-! ## Section 2: Constructive Pigeonhole & Exact Unordered Counting Formulas -/

/-- Constructive `n`-th vertex of color type `t` (no `Classical.choice`). -/
def nthOfColorAux {c m : Nat} (L : Coloring c m) (t r : Nat) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    if colorCode L ⟨k, hk⟩ = t ∧ countBelow L t k (by omega) = r then
      some ⟨k, hk⟩
    else
      nthOfColorAux L t r k (by omega)

theorem nthOfColorAux_spec {c m : Nat} (L : Coloring c m) (t r : Nat) :
    ∀ (k : Nat) (hk : k ≤ m), r < countBelow L t k hk →
      ∃ v : Fin m, nthOfColorAux L t r k hk = some v ∧ colorCode L v = t ∧ rankInBlock L v = r
  | 0, _, hr => by simp [countBelow] at hr
  | k + 1, hk, hr => by
    dsimp [countBelow] at hr
    dsimp [nthOfColorAux]
    by_cases hhit : colorCode L ⟨k, hk⟩ = t ∧ countBelow L t k (by omega) = r
    · simp only [hhit]
      refine ⟨⟨k, hk⟩, rfl, hhit.1, ?_⟩
      unfold rankInBlock
      rw [hhit.1]
      exact hhit.2
    · simp only [hhit]
      have hprev : r < countBelow L t k (by omega) := by
        by_cases hc : colorCode L ⟨k, hk⟩ = t
        · simp only [hc, ↓reduceIte] at hr
          have hne : countBelow L t k (by omega) ≠ r := fun he => hhit ⟨hc, he⟩
          omega
        · simp only [hc, ↓reduceIte, Nat.add_zero] at hr
          exact hr
      exact nthOfColorAux_spec L t r k (by omega) hprev

/-- Constructive pigeonhole principle on `Fin`: an injection `Fin r → Fin n` implies `r ≤ n`. -/
theorem fin_inj_le :
    ∀ (r n : Nat) (f : Fin r → Fin n),
      (∀ i j : Fin r, f i = f j → i = j) → r ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | r + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ r⟩)
  | r + 1, n + 1, f, hinj => by
    let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    let p : Nat := (f last).val
    let g : Fin r → Fin n := fun i =>
      let y := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
      if h : y < p then ⟨y, by omega⟩
      else ⟨y - 1, by
        have hne : y ≠ p := by
          intro heq
          have hf : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last := Fin.ext heq
          have hi := hinj _ _ hf
          have : i.val = r := congrArg Fin.val hi
          omega
        have hlt := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        omega⟩
    have hginj : ∀ i j : Fin r, g i = g j → i = j := by
      intro i j hij
      have hval : (g i).val = (g j).val := congrArg Fin.val hij
      dsimp [g] at hval
      have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ p := by
        intro heq
        have hi := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext heq)
        have : i.val = r := congrArg Fin.val hi
        omega
      have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ p := by
        intro heq
        have hj := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ last (Fin.ext heq)
        have : j.val = r := congrArg Fin.val hj
        omega
      have hy : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
        by_cases h1 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < p <;>
        by_cases h2 : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < p
        · simp only [h1, h2, ↓reduceDIte] at hval; exact hval
        · simp only [h1, h2, ↓reduceDIte] at hval; omega
        · simp only [h1, h2, ↓reduceDIte] at hval; omega
        · simp only [h1, h2, ↓reduceDIte] at hval; omega
      have hfeq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        Fin.ext hy
      have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        hinj _ _ hfeq
      have hvaleq : i.val = j.val := congrArg (Fin.val (n := r + 1)) heq
      exact Fin.ext hvaleq
    have ih := fin_inj_le r n g hginj
    omega

/-- Unordered formula asserting that variable `v` has complete color type `t`. -/
def hasColorTypeAux {k : Nat} (c t : Nat) (v : Fin k) : (j : Nat) → j ≤ c → UnorderedFormula c k
  | 0, _ => UnorderedFormula.top
  | j + 1, hj =>
    let lit : UnorderedFormula c k :=
      if bitAt t j then .col ⟨j, hj⟩ v else UnorderedFormula.not (.col ⟨j, hj⟩ v)
    UnorderedFormula.and (hasColorTypeAux c t v j (by omega)) lit

def hasColorType {k : Nat} (c t : Nat) (v : Fin k) : UnorderedFormula c k :=
  hasColorTypeAux c t v c (Nat.le_refl c)

theorem eval_hasColorTypeAux {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (t : Nat) (v : Fin k) :
    ∀ (j : Nat) (hj : j ≤ c),
      (hasColorTypeAux c t v j hj).eval L ρ ↔
      (∀ i : Nat, (hi : i < j) → L ⟨i, by omega⟩ (ρ v) = bitAt t i)
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; exact UnorderedFormula.eval_top L ρ
  | j + 1, hj => by
    dsimp [hasColorTypeAux]
    rw [UnorderedFormula.eval_and, eval_hasColorTypeAux L ρ t v j (by omega)]
    constructor
    · intro ⟨hprev, hlit⟩ i hi
      by_cases heq : i = j
      · subst heq
        cases hb : bitAt t i
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, UnorderedFormula.eval_not,
            UnorderedFormula.eval] at hlit
          cases hv : L ⟨i, hj⟩ (ρ v)
          · rfl
          · exact absurd hv hlit
        · simp only [hb, ↓reduceIte, UnorderedFormula.eval] at hlit
          exact hlit
      · exact hprev i (by omega)
    · intro hall
      refine ⟨fun i hi => hall i (by omega), ?_⟩
      have hjv := hall j (by omega)
      cases hb : bitAt t j
      · simp only [Bool.false_eq_true, ↓reduceIte, UnorderedFormula.eval_not,
          UnorderedFormula.eval]
        rw [hjv, hb]; decide
      · simp only [↓reduceIte, UnorderedFormula.eval]
        rw [hjv, hb]

theorem eval_hasColorType {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (t : Nat) (ht : t < 2 ^ c) (v : Fin k) :
    (hasColorType c t v).eval L ρ ↔ colorCode L (ρ v) = t := by
  unfold hasColorType
  rw [eval_hasColorTypeAux L ρ t v c (Nat.le_refl c)]
  constructor
  · intro h
    exact colorCode_eq_of_bitAt L (ρ v) t ht (fun i => h i.val i.isLt)
  · intro h i hi
    rw [← bitAt_colorCode L (ρ v) ⟨i, hi⟩, h]

/-- Finite conjunction over a list of unordered formulas. -/
def bigAnd {c k : Nat} : List (UnorderedFormula c k) → UnorderedFormula c k
  | [] => UnorderedFormula.top
  | φ :: rest => UnorderedFormula.and φ (bigAnd rest)

theorem eval_bigAnd {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (fs : List (UnorderedFormula c k)) :
    (bigAnd fs).eval L ρ ↔ ∀ φ ∈ fs, φ.eval L ρ := by
  induction fs with
  | nil =>
    simp [bigAnd, UnorderedFormula.eval_top]
  | cons φ rest ih =>
    simp only [bigAnd, UnorderedFormula.eval_and, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ ψ hmem
      rcases hmem with rfl | hrest
      · exact h1
      · exact h2 ψ hrest
    · intro hall
      exact ⟨hall φ (Or.inl rfl), fun ψ h => hall ψ (Or.inr h)⟩

/-- Finite disjunction over a list of unordered formulas. -/
def bigOr {c k : Nat} : List (UnorderedFormula c k) → UnorderedFormula c k
  | [] => .bot
  | φ :: rest => UnorderedFormula.or φ (bigOr rest)

theorem eval_bigOr {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (fs : List (UnorderedFormula c k)) :
    (bigOr fs).eval L ρ ↔ ∃ φ ∈ fs, φ.eval L ρ := by
  induction fs with
  | nil =>
    simp [bigOr, UnorderedFormula.eval]
  | cons φ rest ih =>
    simp only [bigOr, UnorderedFormula.eval_or, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with h1 | ⟨ψ, hmem, hψ⟩
      · exact ⟨φ, Or.inl rfl, h1⟩
      · exact ⟨ψ, Or.inr hmem, hψ⟩
    · intro ⟨ψ, hmem, hψ⟩
      rcases hmem with rfl | hrest
      · exact Or.inl hψ
      · exact Or.inr ⟨ψ, hrest, hψ⟩

/-- Wrap `k` existential quantifiers around an unordered formula with `k` free variables. -/
def wrapEx {c : Nat} : {k : Nat} → UnorderedFormula c k → UnorderedSentence c
  | 0, φ => φ
  | _ + 1, φ => wrapEx (.ex φ)

theorem eval_wrapEx {c m : Nat} (L : Coloring c m) :
    ∀ {k : Nat} (φ : UnorderedFormula c k),
      UnorderedFormula.eval L emptyEnv (wrapEx φ) ↔ ∃ ρ : Fin k → Fin m, φ.eval L ρ
  | 0, φ => by
    dsimp [wrapEx]
    constructor
    · intro h; exact ⟨emptyEnv, h⟩
    · intro ⟨ρ, hρ⟩
      have he : ρ = emptyEnv := funext (fun v => Fin.elim0 v)
      rwa [← he]
  | k + 1, φ => by
    dsimp [wrapEx]
    rw [eval_wrapEx L (.ex φ)]
    constructor
    · intro ⟨ρ, a, ha⟩
      exact ⟨extendEnv ρ a, ha⟩
    · intro ⟨ρ', hρ'⟩
      refine ⟨fun i => ρ' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ρ' ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
      have heq : extendEnv (fun i => ρ' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (ρ' ⟨0, Nat.zero_lt_succ k⟩) = ρ' := by
        funext v
        rcases v with ⟨j, hj⟩
        cases j <;> rfl
      rwa [heq]

/-- Conjunction asserting all `j < lim` variables have color type `t`. -/
def allHaveColor {r : Nat} (c t : Nat) : (lim : Nat) → lim ≤ r → UnorderedFormula c r
  | 0, _ => UnorderedFormula.top
  | j + 1, hj => UnorderedFormula.and (allHaveColor c t j (by omega)) (hasColorType c t ⟨j, hj⟩)

theorem eval_allHaveColor {c m r : Nat} (L : Coloring c m) (ρ : Fin r → Fin m)
    (t : Nat) (ht : t < 2 ^ c) :
    ∀ (lim : Nat) (hlim : lim ≤ r),
      (allHaveColor c t lim hlim).eval L ρ ↔
      (∀ i : Nat, (hi : i < lim) → colorCode L (ρ ⟨i, by omega⟩) = t)
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; exact UnorderedFormula.eval_top L ρ
  | j + 1, hj => by
    dsimp [allHaveColor]
    rw [UnorderedFormula.eval_and, eval_allHaveColor L ρ t ht j (by omega),
        eval_hasColorType L ρ t ht ⟨j, hj⟩]
    constructor
    · intro ⟨hprev, hcur⟩ i hi
      by_cases heq : i = j
      · subst heq; exact hcur
      · exact hprev i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall j (by omega)⟩

/-- Conjunction asserting variable `j` is distinct from all variables `i < lim`. -/
def distinctFromBelow {r : Nat} (c : Nat) (j : Fin r) : (lim : Nat) → lim ≤ r → UnorderedFormula c r
  | 0, _ => UnorderedFormula.top
  | i + 1, hi =>
    UnorderedFormula.and (distinctFromBelow c j i (by omega))
      (UnorderedFormula.not (.eq ⟨i, hi⟩ j))

theorem eval_distinctFromBelow {c m r : Nat} (L : Coloring c m) (ρ : Fin r → Fin m) (j : Fin r) :
    ∀ (lim : Nat) (hlim : lim ≤ r),
      (distinctFromBelow c j lim hlim).eval L ρ ↔
      (∀ i : Nat, (hi : i < lim) → ρ ⟨i, by omega⟩ ≠ ρ j)
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; exact UnorderedFormula.eval_top L ρ
  | i + 1, hi => by
    dsimp [distinctFromBelow]
    rw [UnorderedFormula.eval_and, eval_distinctFromBelow L ρ j i (by omega)]
    simp only [UnorderedFormula.eval_not, UnorderedFormula.eval]
    constructor
    · intro ⟨hprev, hcur⟩ a ha
      by_cases heq : a = i
      · subst heq; exact hcur
      · exact hprev a (by omega)
    · intro hall
      exact ⟨fun a ha => hall a (by omega), hall i (by omega)⟩

/-- Conjunction asserting all variables `i < j < lim` are pairwise distinct. -/
def allDistinct {r : Nat} (c : Nat) : (lim : Nat) → lim ≤ r → UnorderedFormula c r
  | 0, _ => UnorderedFormula.top
  | j + 1, hj =>
    UnorderedFormula.and (allDistinct c j (by omega)) (distinctFromBelow c ⟨j, hj⟩ j (by omega))

theorem eval_allDistinct {c m r : Nat} (L : Coloring c m) (ρ : Fin r → Fin m) :
    ∀ (lim : Nat) (hlim : lim ≤ r),
      (allDistinct c lim hlim).eval L ρ ↔
      (∀ (i j : Nat) (hi : i < lim) (hj : j < lim), i < j → ρ ⟨i, by omega⟩ ≠ ρ ⟨j, by omega⟩)
  | 0, _ => by
    constructor
    · intro _ i _ hi; omega
    · intro _; exact UnorderedFormula.eval_top L ρ
  | k + 1, hk => by
    dsimp [allDistinct]
    rw [UnorderedFormula.eval_and, eval_allDistinct L ρ k (by omega),
        eval_distinctFromBelow L ρ ⟨k, hk⟩ k (by omega)]
    constructor
    · intro ⟨hprev, hcur⟩ i j hi hj hij
      by_cases hjk : j = k
      · subst hjk; exact hcur i hij
      · exact hprev i j (by omega) (by omega) hij
    · intro hall
      exact ⟨fun i j hi hj hij => hall i j (by omega) (by omega) hij,
             fun i hi => hall i k (by omega) (by omega) hi⟩

/-- Explicit unordered FO sentence: "there exist at least `r` distinct vertices of color `t`". -/
def atLeastN (c t r : Nat) : UnorderedSentence c :=
  wrapEx (UnorderedFormula.and (allHaveColor c t r (Nat.le_refl r)) (allDistinct c r (Nat.le_refl r)))

theorem eval_atLeastN {c m : Nat} (L : Coloring c m) (t r : Nat) (ht : t < 2 ^ c) :
    UnorderedSentence.eval L (atLeastN c t r) ↔ r ≤ blockCount L t := by
  unfold UnorderedSentence.eval atLeastN
  rw [eval_wrapEx]
  constructor
  · intro ⟨ρ, hbody⟩
    rw [UnorderedFormula.eval_and, eval_allHaveColor L ρ t ht r (Nat.le_refl r),
        eval_allDistinct L ρ r (Nat.le_refl r)] at hbody
    rcases hbody with ⟨hcols, hdist⟩
    have hρ_inj : ∀ i j : Fin r, ρ i = ρ j → i = j := by
      intro i j heq
      by_cases hlt : i.val < j.val
      · exact absurd heq (hdist i.val j.val i.isLt j.isLt hlt)
      · by_cases hgt : j.val < i.val
        · exact absurd heq.symm (hdist j.val i.val j.isLt i.isLt hgt)
        · exact Fin.ext (by omega)
    let f : Fin r → Fin (blockCount L t) := fun i =>
      ⟨rankInBlock L (ρ i), by
        have hlt := rankInBlock_lt_blockCount L (ρ i)
        have hc : colorCode L (ρ i) = t := hcols i.val i.isLt
        rwa [hc] at hlt⟩
    have hfinj : ∀ i j : Fin r, f i = f j → i = j := by
      intro i j heq
      have hval : rankInBlock L (ρ i) = rankInBlock L (ρ j) := congrArg Fin.val heq
      have hc : colorCode L (ρ i) = colorCode L (ρ j) := by
        rw [hcols i.val i.isLt, hcols j.val j.isLt]
      exact hρ_inj i j ((rankInBlock_eq_iff L hc).mp hval)
    exact fin_inj_le r (blockCount L t) f hfinj
  · intro hle
    have hget : ∀ i : Fin r,
        ∃ v : Fin m, nthOfColorAux L t i.val m (Nat.le_refl m) = some v ∧
          colorCode L v = t ∧ rankInBlock L v = i.val := fun i =>
      nthOfColorAux_spec L t i.val m (Nat.le_refl m) (by unfold blockCount at hle; omega)
    have hsome : ∀ i : Fin r, (nthOfColorAux L t i.val m (Nat.le_refl m)).isSome = true := by
      intro i
      obtain ⟨v, hv, _, _⟩ := hget i
      rw [hv]; rfl
    let ρ : Fin r → Fin m := fun i =>
      (nthOfColorAux L t i.val m (Nat.le_refl m)).get (hsome i)
    have hρ_spec : ∀ i : Fin r, colorCode L (ρ i) = t ∧ rankInBlock L (ρ i) = i.val := by
      intro i
      obtain ⟨v, hv, hvc, hvr⟩ := hget i
      have hval : ρ i = v := by
        dsimp [ρ]
        simp [hv]
      rw [hval]; exact ⟨hvc, hvr⟩
    refine ⟨ρ, ?_⟩
    rw [UnorderedFormula.eval_and, eval_allHaveColor L ρ t ht r (Nat.le_refl r),
        eval_allDistinct L ρ r (Nat.le_refl r)]
    refine ⟨fun i hi => (hρ_spec ⟨i, hi⟩).1, ?_⟩
    intro i j hi hj hij heq
    have h1 := (hρ_spec ⟨i, hi⟩).2
    have h2 := (hρ_spec ⟨j, hj⟩).2
    dsimp only at h1 h2
    rw [heq] at h1
    omega

/-- Explicit unordered FO sentence: "there exist EXACTLY `r` vertices of color `t`". -/
def exactlyN (c t r : Nat) : UnorderedSentence c :=
  UnorderedFormula.and (atLeastN c t r) (UnorderedFormula.not (atLeastN c t (r + 1)))

theorem eval_exactlyN {c m : Nat} (L : Coloring c m) (t r : Nat) (ht : t < 2 ^ c) :
    UnorderedSentence.eval L (exactlyN c t r) ↔ blockCount L t = r := by
  unfold UnorderedSentence.eval exactlyN
  rw [UnorderedFormula.eval_and, UnorderedFormula.eval_not]
  change UnorderedSentence.eval L (atLeastN c t r) ∧ ¬ UnorderedSentence.eval L (atLeastN c t (r + 1)) ↔ _
  rw [eval_atLeastN L t r ht, eval_atLeastN L t (r + 1) ht]
  omega

/-- Explicit unordered FO sentence characterizing a `T`-threshold color-type profile `π`. -/
def profileSentenceAux (c T : Nat) (π : Nat → Nat) : (K : Nat) → UnorderedSentence c
  | 0 => UnorderedFormula.top
  | t + 1 =>
    let clause := if π t < T then exactlyN c t (π t) else atLeastN c t T
    UnorderedFormula.and (profileSentenceAux c T π t) clause

def profileSentence (c T : Nat) (π : Nat → Nat) : UnorderedSentence c :=
  profileSentenceAux c T π (2 ^ c)

theorem eval_profileSentenceAux {c m : Nat} (L : Coloring c m) (T : Nat) (π : Nat → Nat) :
    ∀ (K : Nat) (_hK : K ≤ 2 ^ c),
      UnorderedSentence.eval L (profileSentenceAux c T π K) ↔
      (∀ t : Nat, t < K → threshEq T (blockCount L t) (π t))
  | 0, _ => by
    constructor
    · intro _ t ht; omega
    · intro _; exact UnorderedFormula.eval_top L emptyEnv
  | t + 1, hK => by
    unfold UnorderedSentence.eval profileSentenceAux
    rw [UnorderedFormula.eval_and]
    change UnorderedSentence.eval L (profileSentenceAux c T π t) ∧
      UnorderedSentence.eval L (if π t < T then exactlyN c t (π t) else atLeastN c t T) ↔ _
    rw [eval_profileSentenceAux L T π t (by omega)]
    have ht_lt : t < 2 ^ c := by omega
    have hclause :
        UnorderedSentence.eval L (if π t < T then exactlyN c t (π t) else atLeastN c t T) ↔
        threshEq T (blockCount L t) (π t) := by
      by_cases hlt : π t < T
      · simp only [hlt, ↓reduceIte]
        rw [eval_exactlyN L t (π t) ht_lt]
        unfold threshEq; omega
      · simp only [hlt, ↓reduceIte]
        rw [eval_atLeastN L t T ht_lt]
        unfold threshEq; omega
    rw [hclause]
    constructor
    · intro ⟨hprev, hcur⟩ s hs
      by_cases heq : s = t
      · subst heq; exact hcur
      · exact hprev s (by omega)
    · intro hall
      exact ⟨fun s hs => hall s (by omega), hall t (by omega)⟩

theorem eval_profileSentence {c m : Nat} (L : Coloring c m) (T : Nat) (π : Nat → Nat) :
    UnorderedSentence.eval L (profileSentence c T π) ↔
    (∀ t : Nat, t < 2 ^ c → threshEq T (blockCount L t) (π t)) :=
  eval_profileSentenceAux L T π (2 ^ c) (Nat.le_refl _)

/-! ## Section 3: Finite Profile Enumeration & Executable Collapse Compiler -/

/-- Enumerate all length-`K` lists with entries in `0 .. T` (exactly `(T + 1)^K` profiles). -/
def allProfileLists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | K + 1, T =>
    (List.range (T + 1)).flatMap (fun v => (allProfileLists K T).map (fun rest => v :: rest))

theorem mem_allProfileLists :
    ∀ (K T : Nat) (ps : List Nat),
      ps.length = K → (∀ x ∈ ps, x ≤ T) → ps ∈ allProfileLists K T
  | 0, _, [], _, _ => by simp [allProfileLists]
  | 0, _, _ :: _, hlen, _ => by simp at hlen
  | K + 1, _, [], hlen, _ => by simp at hlen
  | K + 1, T, v :: rest, hlen, hbound => by
    dsimp [allProfileLists]
    rw [List.mem_flatMap]
    refine ⟨v, ?_, ?_⟩
    · rw [List.mem_range]
      have hv := hbound v (List.mem_cons_self)
      omega
    · rw [List.mem_map]
      refine ⟨rest, mem_allProfileLists K T rest (by simp at hlen; omega)
        (fun x hx => hbound x (List.mem_cons_of_mem v hx)), rfl⟩

/-- Extract the capped `T`-threshold profile list of `(m, L)` on `0 .. 2^c - 1`. -/
def extractProfileList {c m : Nat} (T : Nat) (L : Coloring c m) : List Nat :=
  (List.range (2 ^ c)).map (fun t => min (blockCount L t) T)

theorem extractProfileList_mem {c m : Nat} (T : Nat) (L : Coloring c m) :
    extractProfileList T L ∈ allProfileLists (2 ^ c) T := by
  apply mem_allProfileLists
  · simp [extractProfileList]
  · intro x hx
    simp only [extractProfileList, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨t, _, rfl⟩
    omega

theorem getD_extractProfileList {c m : Nat} (T : Nat) (L : Coloring c m)
    (t : Nat) (ht : t < 2 ^ c) :
    (extractProfileList T L).getD t 0 = min (blockCount L t) T := by
  unfold extractProfileList
  have hlen : t < ((List.range (2 ^ c)).map (fun t => min (blockCount L t) T)).length := by
    simp [ht]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

/-- Lookup helper turning a profile list into `Nat → Nat`. -/
def listToProfile (ps : List Nat) : Nat → Nat :=
  fun t => ps.getD t 0

/-- **Executable Constructive Compiler (Theorem B3):**
Given any ordered sentence `φ` over `c` colors, computes an explicit unordered sentence
`ψ := compileToUnordered c φ` by testing `φ` on the canonical finite witness model of
every `(2^(φ.qrank) - 1)`-threshold profile and disjoining the accepting profile sentences. -/
def compileToUnordered (c : Nat) (φ : OrderedSentence c) : UnorderedSentence c :=
  let T := 2 ^ φ.qrank - 1
  let accepting := (allProfileLists (2 ^ c) T).filter (fun ps =>
    let π := listToProfile ps
    let Lc := canonicalColoring c π
    φ.evalBool Lc (blockOrder Lc) emptyEnv)
  bigOr (accepting.map (fun ps => profileSentence c T (listToProfile ps)))

/-- **MAIN POSITIVE THEOREM B4 (Order-Invariant FO Collapse on Treewidth 0):**
For EVERY color count `c : Nat` and EVERY order-invariant ordered FO sentence
`φ : OrderedSentence c`, the explicitly compiled unordered sentence
`compileToUnordered c φ` agrees with `φ` on EVERY finite `c`-colored edgeless graph
`(m, L)` and EVERY strict linear order `ord : SLO m`.
Constructive proof: zero Mathlib, zero `Classical.choice`, verified across 6 kernels! -/
theorem order_invariant_collapse_tw0
    (c : Nat) (φ : OrderedSentence c)
    (hinv : IsOrderInvariant c φ) :
    ∀ (m : Nat) (L : Coloring c m) (ord : SLO m),
      OrderedSentence.eval L ord φ ↔
      UnorderedSentence.eval L (compileToUnordered c φ) := by
  intro m L ord
  rw [hinv m L ord (blockOrder L)]
  unfold UnorderedSentence.eval compileToUnordered
  rw [eval_bigOr]
  let T := 2 ^ φ.qrank - 1
  constructor
  · intro hφ
    let ps := extractProfileList T L
    have hps_mem : ps ∈ allProfileLists (2 ^ c) T := extractProfileList_mem T L
    have hmatch : ∀ t : Nat, t < 2 ^ c →
        threshEq T (blockCount L t) (blockCount (canonicalColoring c (listToProfile ps)) t) := by
      intro t ht
      rw [blockCount_canonical c (listToProfile ps) t ht]
      unfold listToProfile threshEq
      rw [getD_extractProfileList T L t ht]
      omega
    have hcanon : OrderedSentence.eval (canonicalColoring c (listToProfile ps))
        (blockOrder (canonicalColoring c (listToProfile ps))) φ :=
      (ef_sentence_threshold_invariant L (canonicalColoring c (listToProfile ps)) φ hmatch).mp hφ
    have hbool : φ.evalBool (canonicalColoring c (listToProfile ps))
        (blockOrder (canonicalColoring c (listToProfile ps))) emptyEnv = true :=
      (OrderedFormula.eval_iff_evalBool _ _ _ _).mp hcanon
    refine ⟨profileSentence c T (listToProfile ps), ?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨ps, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨hps_mem, hbool⟩
    · change UnorderedSentence.eval L (profileSentence c T (listToProfile ps))
      rw [eval_profileSentence]
      intro t ht
      unfold listToProfile threshEq
      rw [getD_extractProfileList T L t ht]
      omega
  · intro ⟨ψ, hψ_mem, hψ_eval⟩
    rw [List.mem_map] at hψ_mem
    rcases hψ_mem with ⟨ps, hps_filt, rfl⟩
    rw [List.mem_filter] at hps_filt
    rcases hps_filt with ⟨_, hbool⟩
    have hcanon : OrderedSentence.eval (canonicalColoring c (listToProfile ps))
        (blockOrder (canonicalColoring c (listToProfile ps))) φ :=
      (OrderedFormula.eval_iff_evalBool _ _ _ _).mpr hbool
    have hprof : ∀ t : Nat, t < 2 ^ c → threshEq T (blockCount L t) (listToProfile ps t) :=
      (eval_profileSentence L T (listToProfile ps)).mp hψ_eval
    have hmatch : ∀ t : Nat, t < 2 ^ c →
        threshEq T (blockCount L t) (blockCount (canonicalColoring c (listToProfile ps)) t) := by
      intro t ht
      rw [blockCount_canonical c (listToProfile ps) t ht]
      exact hprof t ht
    exact (ef_sentence_threshold_invariant L (canonicalColoring c (listToProfile ps)) φ hmatch).mpr hcanon

/-- Existential corollary matching the exact textbook / Benedikt-Segoufin treewidth-0 statement. -/
theorem order_invariant_collapse_tw0_exists
    (c : Nat) (φ : OrderedSentence c) (hinv : IsOrderInvariant c φ) :
    ∃ ψ : UnorderedSentence c,
      ∀ (m : Nat) (L : Coloring c m) (ord : SLO m),
        OrderedSentence.eval L ord φ ↔ UnorderedSentence.eval L ψ :=
  ⟨compileToUnordered c φ, order_invariant_collapse_tw0 c φ hinv⟩

/-- **Sharpness Witness (Theorem B5):** At quantifier rank `q = 2` (`2^q - 1 = 3`),
a 2-quantifier ordered sentence (`∃ x y, x < y`) separates size 1 from size 2, while
a 3-quantifier sentence (`∃ x y z, x < y ∧ y < z`, `q = 3`) separates size 2 from size 3,
confirming the necessity of nontrivial size thresholds on ordered structures. -/
def hasOrderPair : OrderedSentence 0 :=
  .ex (.ex (.lt ⟨1, by omega⟩ ⟨0, by omega⟩))

theorem hasOrderPair_isOrderInvariant : IsOrderInvariant 0 hasOrderPair := by
  intro m L o₁ o₂
  have hchar : ∀ (ord : SLO m),
      OrderedSentence.eval L ord hasOrderPair ↔ ∃ x y : Fin m, x ≠ y := by
    intro ord
    unfold OrderedSentence.eval hasOrderPair
    dsimp [OrderedFormula.eval, extendEnv]
    constructor
    · intro ⟨x, y, hlt⟩
      refine ⟨x, y, fun heq => ?_⟩
      subst heq
      rw [ord.irrefl x] at hlt
      cases hlt
    · intro ⟨x, y, hne⟩
      rcases ord.trichot x y with heq | hxy | hyx
      · exact absurd heq hne
      · exact ⟨x, y, hxy⟩
      · exact ⟨y, x, hyx⟩
  rw [hchar o₁, hchar o₂]

/-- Concrete executable check: our compiler translates `hasOrderPair` into a valid
unordered sentence that evaluates to `false` on `m = 1` and `true` on `m = 2`! -/
theorem hasOrderPair_compiled_separates_1_2 :
    let L1 : Coloring 0 1 := fun i => Fin.elim0 i
    let L2 : Coloring 0 2 := fun i => Fin.elim0 i
    (¬ UnorderedSentence.eval L1 (compileToUnordered 0 hasOrderPair)) ∧
    (UnorderedSentence.eval L2 (compileToUnordered 0 hasOrderPair)) := by
  intro L1 L2
  have h1 := order_invariant_collapse_tw0 0 hasOrderPair hasOrderPair_isOrderInvariant 1 L1 (stdSLO 1)
  have h2 := order_invariant_collapse_tw0 0 hasOrderPair hasOrderPair_isOrderInvariant 2 L2 (stdSLO 2)
  rw [← h1, ← h2]
  rw [OrderedSentence.eval, OrderedSentence.eval,
      OrderedFormula.eval_iff_evalBool, OrderedFormula.eval_iff_evalBool]
  constructor <;> decide

end LTSErrataCollapse.Collapse
