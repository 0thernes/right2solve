-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# First-Order Logic on Finite Colored Graphs (Ordered & Unordered)

Zero-Mathlib deep embedding of de Bruijn First-Order Logic over finite `c`-colored
edgeless graphs (treewidth 0), parameterized by an explicit strict linear order
`SLO m` on `Fin m` so Lean 4 typeclass synthesis can never silently shadow the order.
Provides both `Prop`-valued semantics (`eval`) and computable `Bool`-valued semantics
(`evalBool`) with a constructive soundness/completeness equivalence proof.
-/

@[expose] public section

namespace LTSErrataCollapse.FO

/-- Explicit decidable strict linear order on `Fin m`. Storing `lt` as a `Bool`-valued
relation makes finite-model evaluation computable without `Classical.choice`. -/
structure SLO (m : Nat) where
  lt : Fin m → Fin m → Bool
  irrefl : ∀ x : Fin m, lt x x = false
  trans : ∀ x y z : Fin m, lt x y = true → lt y z = true → lt x z = true
  trichot : ∀ x y : Fin m, x = y ∨ lt x y = true ∨ lt y x = true

/-- Asymmetry follows from irreflexivity and transitivity. -/
theorem SLO.asymm {m : Nat} (ord : SLO m) {x y : Fin m}
    (hxy : ord.lt x y = true) : ord.lt y x = false := by
  cases h : ord.lt y x
  · rfl
  · have hxx := ord.trans x y x hxy h
    rw [ord.irrefl x] at hxx
    cases hxx

/-- The standard ascending order on `Fin m`. -/
def stdSLO (m : Nat) : SLO m where
  lt x y := decide (x.val < y.val)
  irrefl x := by simp
  trans x y z h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  trichot x y := by
    by_cases h1 : x.val < y.val
    · exact Or.inr (Or.inl (by simp [h1]))
    · by_cases h2 : y.val < x.val
      · exact Or.inr (Or.inr (by simp [h2]))
      · left; exact Fin.ext (by omega)

/-- The reversed descending order on `Fin m`. -/
def revSLO (m : Nat) : SLO m where
  lt x y := decide (y.val < x.val)
  irrefl x := by simp
  trans x y z h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  trichot x y := by
    by_cases h1 : y.val < x.val
    · exact Or.inr (Or.inl (by simp [h1]))
    · by_cases h2 : x.val < y.val
      · exact Or.inr (Or.inr (by simp [h2]))
      · left; exact Fin.ext (by omega)

/-- `c`-coloring of a finite vertex set `Fin m`. -/
abbrev Coloring (c m : Nat) := Fin c → Fin m → Bool

/-- Extend a variable assignment `ρ : Fin k → Fin m` by binding de Bruijn index `0` to `a`. -/
def extendEnv {k m : Nat} (ρ : Fin k → Fin m) (a : Fin m) : Fin (k + 1) → Fin m
  | ⟨0, _⟩ => a
  | ⟨i + 1, hi⟩ => ρ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Deep-embedded first-order formulas with `c` unary color predicates, equality,
and an explicit binary order relation `lt`, with `k` free de Bruijn variables. -/
inductive OrderedFormula (c : Nat) : Nat → Type where
  | bot {k} : OrderedFormula c k
  | eq {k} (x y : Fin k) : OrderedFormula c k
  | col {k} (i : Fin c) (x : Fin k) : OrderedFormula c k
  | lt {k} (x y : Fin k) : OrderedFormula c k
  | imp {k} (φ ψ : OrderedFormula c k) : OrderedFormula c k
  | ex {k} (φ : OrderedFormula c (k + 1)) : OrderedFormula c k

/-- Sentences in the ordered `c`-colored language (0 free variables). -/
abbrev OrderedSentence (c : Nat) := OrderedFormula c 0

/-- Deep-embedded unordered first-order formulas (omitting `lt`). -/
inductive UnorderedFormula (c : Nat) : Nat → Type where
  | bot {k} : UnorderedFormula c k
  | eq {k} (x y : Fin k) : UnorderedFormula c k
  | col {k} (i : Fin c) (x : Fin k) : UnorderedFormula c k
  | imp {k} (φ ψ : UnorderedFormula c k) : UnorderedFormula c k
  | ex {k} (φ : UnorderedFormula c (k + 1)) : UnorderedFormula c k

/-- Sentences in the unordered `c`-colored language (0 free variables). -/
abbrev UnorderedSentence (c : Nat) := UnorderedFormula c 0

/-- Quantifier rank of an ordered formula. -/
def OrderedFormula.qrank {c : Nat} : {k : Nat} → OrderedFormula c k → Nat
  | _, .bot => 0
  | _, .eq _ _ => 0
  | _, .col _ _ => 0
  | _, .lt _ _ => 0
  | _, .imp φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ => φ.qrank + 1

/-- Boolean connectives derived from `bot` and `imp` for unordered formulas. -/
def UnorderedFormula.not {c k : Nat} (φ : UnorderedFormula c k) : UnorderedFormula c k :=
  .imp φ .bot

def UnorderedFormula.top {c k : Nat} : UnorderedFormula c k :=
  .imp .bot .bot

def UnorderedFormula.or {c k : Nat} (φ ψ : UnorderedFormula c k) : UnorderedFormula c k :=
  .imp (.not φ) ψ

def UnorderedFormula.and {c k : Nat} (φ ψ : UnorderedFormula c k) : UnorderedFormula c k :=
  .not (.imp φ (.not ψ))

/-- Boolean connectives for ordered formulas. -/
def OrderedFormula.not {c k : Nat} (φ : OrderedFormula c k) : OrderedFormula c k :=
  .imp φ .bot

def OrderedFormula.and {c k : Nat} (φ ψ : OrderedFormula c k) : OrderedFormula c k :=
  .not (.imp φ (.not ψ))

/-- Prop-valued semantics of `OrderedFormula` under an explicit `SLO m`. -/
def OrderedFormula.eval {c m : Nat} (L : Coloring c m) (ord : SLO m) :
    {k : Nat} → (Fin k → Fin m) → OrderedFormula c k → Prop
  | _, _, .bot => False
  | _, ρ, .eq x y => ρ x = ρ y
  | _, ρ, .col i x => L i (ρ x) = true
  | _, ρ, .lt x y => ord.lt (ρ x) (ρ y) = true
  | _, ρ, .imp φ ψ => φ.eval L ord ρ → ψ.eval L ord ρ
  | _, ρ, .ex φ => ∃ a : Fin m, φ.eval L ord (extendEnv ρ a)

/-- Decidable finite existential check over `Fin m`. -/
def finAny (m : Nat) (p : Fin m → Bool) : Bool :=
  match m with
  | 0 => false
  | k + 1 => p ⟨k, Nat.lt_succ_self k⟩ || finAny k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finAny_eq_true {m : Nat} (p : Fin m → Bool) :
    finAny m p = true ↔ ∃ a : Fin m, p a = true := by
  induction m with
  | zero =>
    constructor
    · intro h; simp [finAny] at h
    · intro ⟨a, _⟩; exact Fin.elim0 a
  | succ k ih =>
    simp only [finAny, Bool.or_eq_true]
    rw [ih]
    constructor
    · intro h
      rcases h with hlast | ⟨i, hi⟩
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · intro ⟨a, ha⟩
      by_cases hlt : a.val < k
      · right; exact ⟨⟨a.val, hlt⟩, ha⟩
      · left
        have heq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        rw [← heq]; exact ha

/-- Computable Bool-valued semantics of `OrderedFormula`. -/
def OrderedFormula.evalBool {c m : Nat} (L : Coloring c m) (ord : SLO m) :
    {k : Nat} → (Fin k → Fin m) → OrderedFormula c k → Bool
  | _, _, .bot => false
  | _, ρ, .eq x y => decide (ρ x = ρ y)
  | _, ρ, .col i x => L i (ρ x)
  | _, ρ, .lt x y => ord.lt (ρ x) (ρ y)
  | _, ρ, .imp φ ψ => !φ.evalBool L ord ρ || ψ.evalBool L ord ρ
  | _, ρ, .ex φ => finAny m (fun a => φ.evalBool L ord (extendEnv ρ a))

/-- Exact equivalence between Prop-valued and Bool-valued semantics (constructive!). -/
theorem OrderedFormula.eval_iff_evalBool {c m : Nat} (L : Coloring c m) (ord : SLO m) :
    ∀ {k : Nat} (ρ : Fin k → Fin m) (φ : OrderedFormula c k),
      φ.eval L ord ρ ↔ φ.evalBool L ord ρ = true := by
  intro k ρ φ
  induction φ with
  | bot => simp [eval, evalBool]
  | eq x y => simp [eval, evalBool]
  | col i x => simp [eval, evalBool]
  | lt x y => simp [eval, evalBool]
  | imp φ ψ ihφ ihψ =>
    simp only [eval, evalBool, Bool.or_eq_true, Bool.not_eq_true']
    rw [ihφ ρ, ihψ ρ]
    cases φ.evalBool L ord ρ <;> cases ψ.evalBool L ord ρ <;> simp
  | ex φ ih =>
    simp only [eval, evalBool]
    rw [finAny_eq_true]
    constructor
    · intro ⟨a, ha⟩; exact ⟨a, (ih (extendEnv ρ a)).mp ha⟩
    · intro ⟨a, ha⟩; exact ⟨a, (ih (extendEnv ρ a)).mpr ha⟩

/-- Prop-valued semantics of `UnorderedFormula`. -/
def UnorderedFormula.eval {c m : Nat} (L : Coloring c m) :
    {k : Nat} → (Fin k → Fin m) → UnorderedFormula c k → Prop
  | _, _, .bot => False
  | _, ρ, .eq x y => ρ x = ρ y
  | _, ρ, .col i x => L i (ρ x) = true
  | _, ρ, .imp φ ψ => φ.eval L ρ → ψ.eval L ρ
  | _, ρ, .ex φ => ∃ a : Fin m, φ.eval L (extendEnv ρ a)

/-- Computable Bool-valued semantics of `UnorderedFormula`. -/
def UnorderedFormula.evalBool {c m : Nat} (L : Coloring c m) :
    {k : Nat} → (Fin k → Fin m) → UnorderedFormula c k → Bool
  | _, _, .bot => false
  | _, ρ, .eq x y => decide (ρ x = ρ y)
  | _, ρ, .col i x => L i (ρ x)
  | _, ρ, .imp φ ψ => !φ.evalBool L ρ || ψ.evalBool L ρ
  | _, ρ, .ex φ => finAny m (fun a => φ.evalBool L (extendEnv ρ a))

theorem UnorderedFormula.eval_iff_evalBool {c m : Nat} (L : Coloring c m) :
    ∀ {k : Nat} (ρ : Fin k → Fin m) (φ : UnorderedFormula c k),
      φ.eval L ρ ↔ φ.evalBool L ρ = true := by
  intro k ρ φ
  induction φ with
  | bot => simp [eval, evalBool]
  | eq x y => simp [eval, evalBool]
  | col i x => simp [eval, evalBool]
  | imp φ ψ ihφ ihψ =>
    simp only [eval, evalBool, Bool.or_eq_true, Bool.not_eq_true']
    rw [ihφ ρ, ihψ ρ]
    cases φ.evalBool L ρ <;> cases ψ.evalBool L ρ <;> simp
  | ex φ ih =>
    simp only [eval, evalBool]
    rw [finAny_eq_true]
    constructor
    · intro ⟨a, ha⟩; exact ⟨a, (ih (extendEnv ρ a)).mp ha⟩
    · intro ⟨a, ha⟩; exact ⟨a, (ih (extendEnv ρ a)).mpr ha⟩

theorem UnorderedFormula.eval_not {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (φ : UnorderedFormula c k) :
    (UnorderedFormula.not φ).eval L ρ ↔ ¬ φ.eval L ρ := Iff.rfl

theorem UnorderedFormula.eval_top {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m) :
    (UnorderedFormula.top (c := c) (k := k)).eval L ρ := fun h => h

theorem UnorderedFormula.eval_or {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (φ ψ : UnorderedFormula c k) :
    (UnorderedFormula.or φ ψ).eval L ρ ↔ (φ.eval L ρ ∨ ψ.eval L ρ) := by
  rw [UnorderedFormula.eval_iff_evalBool, UnorderedFormula.eval_iff_evalBool,
      UnorderedFormula.eval_iff_evalBool]
  simp only [UnorderedFormula.or, UnorderedFormula.not, UnorderedFormula.evalBool]
  cases φ.evalBool L ρ <;> cases ψ.evalBool L ρ <;> simp

theorem UnorderedFormula.eval_and {c m k : Nat} (L : Coloring c m) (ρ : Fin k → Fin m)
    (φ ψ : UnorderedFormula c k) :
    (UnorderedFormula.and φ ψ).eval L ρ ↔ (φ.eval L ρ ∧ ψ.eval L ρ) := by
  rw [UnorderedFormula.eval_iff_evalBool, UnorderedFormula.eval_iff_evalBool,
      UnorderedFormula.eval_iff_evalBool]
  simp only [UnorderedFormula.and, UnorderedFormula.not, UnorderedFormula.evalBool]
  cases φ.evalBool L ρ <;> cases ψ.evalBool L ρ <;> simp

/-- Empty environment for evaluating closed sentences (`k = 0`). -/
def emptyEnv {m : Nat} : Fin 0 → Fin m := Fin.elim0

/-- Sentence evaluation under explicit `SLO m`. -/
def OrderedSentence.eval {c m : Nat} (L : Coloring c m) (ord : SLO m)
    (φ : OrderedSentence c) : Prop :=
  OrderedFormula.eval L ord emptyEnv φ

/-- Unordered sentence evaluation. -/
def UnorderedSentence.eval {c m : Nat} (L : Coloring c m)
    (ψ : UnorderedSentence c) : Prop :=
  UnorderedFormula.eval L emptyEnv ψ

/-- **Repaired Order-Invariance** on finite `c`-colored edgeless graphs (treewidth 0). -/
def IsOrderInvariant (c : Nat) (φ : OrderedSentence c) : Prop :=
  ∀ (m : Nat) (L : Coloring c m) (o₁ o₂ : SLO m),
    OrderedSentence.eval L o₁ φ ↔ OrderedSentence.eval L o₂ φ

/-- Unordered FO evaluation is invariant under EVERY color-preserving bijection `e : Fin m → Fin m`. -/
theorem UnorderedFormula.eval_perm {c m : Nat} (L₁ L₂ : Coloring c m)
    (e : Fin m → Fin m) (e_inv : Fin m → Fin m)
    (hleft : ∀ x, e_inv (e x) = x) (hright : ∀ y, e (e_inv y) = y)
    (hcol : ∀ i x, L₂ i (e x) = L₁ i x) :
    ∀ {k : Nat} (ρ : Fin k → Fin m) (ψ : UnorderedFormula c k),
      ψ.eval L₁ ρ ↔ ψ.eval L₂ (fun v => e (ρ v)) := by
  have he_inj : ∀ x y, e x = e y → x = y := by
    intro x y h
    have := congrArg e_inv h
    rwa [hleft, hleft] at this
  intro k ρ ψ
  induction ψ with
  | bot => exact Iff.rfl
  | eq x y =>
    simp only [UnorderedFormula.eval]
    exact ⟨fun h => congrArg e h, he_inj _ _⟩
  | col i x =>
    simp only [UnorderedFormula.eval, hcol]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [UnorderedFormula.eval]
    rw [ih₁ ρ, ih₂ ρ]
  | ex φ ih =>
    simp only [UnorderedFormula.eval]
    constructor
    · intro ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      have hsub : extendEnv (fun v => e (ρ v)) (e a) = (fun v => e (extendEnv ρ a v)) := by
        funext v
        rcases v with ⟨j, hj⟩
        cases j <;> rfl
      rw [hsub]
      exact (ih (extendEnv ρ a)).mp ha
    · intro ⟨b, hb⟩
      refine ⟨e_inv b, ?_⟩
      have hsub : extendEnv (fun v => e (ρ v)) b = (fun v => e (extendEnv ρ (e_inv b) v)) := by
        funext v
        rcases v with ⟨j, hj⟩
        cases j with
        | zero => simp [extendEnv, hright]
        | succ j => rfl
      rw [hsub] at hb
      exact (ih (extendEnv ρ (e_inv b))).mpr hb

/-- Corollary for sentences: color-preserving permutations preserve unordered sentence truth. -/
theorem UnorderedSentence.eval_perm {c m : Nat} (L₁ L₂ : Coloring c m)
    (e e_inv : Fin m → Fin m)
    (hleft : ∀ x, e_inv (e x) = x) (hright : ∀ y, e (e_inv y) = y)
    (hcol : ∀ i x, L₂ i (e x) = L₁ i x)
    (ψ : UnorderedSentence c) :
    UnorderedSentence.eval L₁ ψ ↔ UnorderedSentence.eval L₂ ψ := by
  have h := UnorderedFormula.eval_perm L₁ L₂ e e_inv hleft hright hcol emptyEnv ψ
  have he : (fun v : Fin 0 => e (emptyEnv v)) = emptyEnv := funext (fun v => Fin.elim0 v)
  rw [he] at h
  exact h

/-- Explicit treewidth-0 tree decomposition for any edgeless graph on `Fin m` (`m ≥ 1`):
a path tree on `Fin m` with singleton bags `bag i = {i}`, proving every non-empty
edgeless finite graph has treewidth `≤ 0` (matching LTS `HasTreewidthAtMost ⊥ 0`). -/
structure EdgelessTW0Decomp (m : Nat) where
  hm : 1 ≤ m
  treeAdj : Fin m → Fin m → Prop
  bag : Fin m → Fin m → Prop
  bag_singleton : ∀ i v, bag i v ↔ v = i
  covers_vertices : ∀ v, ∃ i, bag i v
  tree_symm : ∀ i j, treeAdj i j → treeAdj j i
  tree_irrefl : ∀ i, ¬ treeAdj i i
  tree_edge_count : ∀ i j, treeAdj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

def edgelessHasTW0 (m : Nat) (hm : 1 ≤ m) : EdgelessTW0Decomp m where
  hm := hm
  treeAdj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  bag i v := v = i
  bag_singleton _ _ := Iff.rfl
  covers_vertices v := ⟨v, rfl⟩
  tree_symm _ _ h := h.symm
  tree_irrefl _ h := by omega
  tree_edge_count _ _ := Iff.rfl

end LTSErrataCollapse.FO
