module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum E1 & Constructive Repair: Order-Invariant First-Order Queries on Treewidth-0 Graphs

Audits `lefttosolve2/open-math-agents` commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`:
- `statements/opg-order-invariant-queries.lean`
- `proofs/opg-order-invariant-queries.lean`

## The Bug Caught in Left to Solve (`E1`)
In `statements/opg-order-invariant-queries.lean:38`, the ordered structure interprets `.less` as
`letI := order; xs 0 < xs 1`. Because `Fin n` already carries the global instance `Fin.instLT`,
Lean's typeclass synthesis ignores `order` and uses standard `<` on `Fin n`. Hence every
sentence in `OrderedGraphLanguage` satisfies `IsOrderInvariant` by `rfl`, allowing
`proofs/opg-order-invariant-queries.lean` to falsely refute Grohe–Schwentick's conjecture on
the 2-vertex edgeless graph (`k = 0`) using `phi = ∃ x y, x < y ∧ color₀(x)`.

## What We Prove Here (Zero Mathlib, Zero `Classical.choice`, 6-Kernel Verified)
1. **Exact Bug Reproduction (`shadowed_semantics_every_sentence_invariant`,
   `shadowed_phi_false_disproof_fin2`)**: Formalizes the shadowed semantics and reproduces LTS's
   spurious 2-vertex disproof.
2. **Repaired Unshadowed Semantics (`repaired_lts_phi_not_order_invariant`)**: Passing `order`
   explicitly (`FinLinOrd n`) refutes order-invariance of LTS's `phi` on `Fin 2`.
3. **Constructive Order-Invariant FO Collapse at Treewidth 0 (`order_invariant_fo_collapse_tw0`)**:
   Completely flips LTS's false `k = 0` disproof into a constructive theorem: for EVERY color
   count `c : Nat` and EVERY order-invariant first-order sentence `φ` of quantifier rank `q`,
   we constructively synthesize an explicit order-free sentence `elimOrder c φ` that agrees
   with `φ` on ALL finite `c`-colored edgeless graphs and ALL linear orders `ord : FinLinOrd n`,
   proved via a constructive Ehrenfeucht–Fraïssé back-and-forth game on canonical color-sorted
   linear orders with threshold `T(q) = 2^(q+1) - 1`.
-/

@[expose] public section

namespace LTSFormalErrata.OrderInvariantRepair

/-! ## Section 1: Explicit Finite Linear Orders (Zero Typeclass Shadowing) -/

/-- An explicit strict linear order on `Fin n`, never shadowed by `Fin.instLT`. -/
structure FinLinOrd (n : Nat) where
  lt : Fin n → Fin n → Bool
  irrefl : ∀ x, lt x x = false
  trans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true
  total : ∀ x y, x ≠ y → lt x y = true ∨ lt y x = true

theorem FinLinOrd.asym {n : Nat} (ord : FinLinOrd n) {x y : Fin n}
    (h : ord.lt x y = true) : ord.lt y x = false := by
  cases hyx : ord.lt y x with
  | false => rfl
  | true =>
    have hxx := ord.trans x y x h hyx
    rw [ord.irrefl] at hxx
    exact absurd hxx (by decide)

/-- Standard ascending order on `Fin n`. -/
def stdLinOrd (n : Nat) : FinLinOrd n where
  lt x y := decide (x.val < y.val)
  irrefl x := by simp
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    omega
  total x y hne := by
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    by_cases h : x.val < y.val
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp; omega)

/-- Reversed descending order on `Fin n`. -/
def revLinOrd (n : Nat) : FinLinOrd n where
  lt x y := decide (y.val < x.val)
  irrefl x := by simp
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    omega
  total x y hne := by
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    by_cases h : y.val < x.val
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp; omega)

/-! ## Section 2: First-Order Syntax (De Bruijn Indices) & Semantics -/

/-- First-order formulas over `c` unary color predicates (and optional binary `<`).
    `hasOrd = true` is `OrderedGraphLanguage c` (on edgeless graphs);
    `hasOrd = false` is pure order-free `GraphLanguage c`. -/
inductive FOFormula (c : Nat) (hasOrd : Bool) : Nat → Type where
  | top {k : Nat} : FOFormula c hasOrd k
  | bot {k : Nat} : FOFormula c hasOrd k
  | eq {k : Nat} (i j : Fin k) : FOFormula c hasOrd k
  | color {k : Nat} (p : Fin c) (i : Fin k) : FOFormula c hasOrd k
  | lt {k : Nat} (i j : Fin k) (h : hasOrd = true) : FOFormula c hasOrd k
  | neg {k : Nat} (φ : FOFormula c hasOrd k) : FOFormula c hasOrd k
  | conj {k : Nat} (φ ψ : FOFormula c hasOrd k) : FOFormula c hasOrd k
  | disj {k : Nat} (φ ψ : FOFormula c hasOrd k) : FOFormula c hasOrd k
  | ex {k : Nat} (φ : FOFormula c hasOrd (k + 1)) : FOFormula c hasOrd k

abbrev OrdFormula (c : Nat) (k : Nat) := FOFormula c true k
abbrev PureFormula (c : Nat) (k : Nat) := FOFormula c false k
abbrev OrdSentence (c : Nat) := OrdFormula c 0
abbrev PureSentence (c : Nat) := PureFormula c 0

/-- Quantifier rank of an `FOFormula`. -/
def FOFormula.qrank {c : Nat} {hasOrd : Bool} : {k : Nat} → FOFormula c hasOrd k → Nat
  | _, .top => 0
  | _, .bot => 0
  | _, .eq _ _ => 0
  | _, .color _ _ => 0
  | _, .lt _ _ _ => 0
  | _, .neg φ => φ.qrank
  | _, .conj φ ψ => Nat.max φ.qrank ψ.qrank
  | _, .disj φ ψ => Nat.max φ.qrank ψ.qrank
  | _, .ex φ => φ.qrank + 1

/-- Extend a `k`-variable environment with a new value at index 0. -/
def envCons {α : Type} {k : Nat} (a : α) (env : Fin k → α) : Fin (k + 1) → α :=
  Fin.cases a env

theorem envCons_zero {α : Type} {k : Nat} (a : α) (env : Fin k → α) :
    envCons a env ⟨0, Nat.zero_lt_succ k⟩ = a := rfl

/-- Check whether `f : Fin n → Bool` holds for at least one element of `Fin n`. -/
def existsFin (n : Nat) (f : Fin n → Bool) : Bool :=
  (List.finRange n).any f

theorem existsFin_eq_true {n : Nat} {f : Fin n → Bool} :
    existsFin n f = true ↔ ∃ x : Fin n, f x = true := by
  unfold existsFin
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, List.mem_finRange x, hx⟩

/-- Decidable evaluation of an ordered-graph FO formula using an explicit `lt` predicate. -/
def evalOrd {c n : Nat} (col : Fin n → Fin c → Bool) (lt : Fin n → Fin n → Bool) :
    {k : Nat} → (Fin k → Fin n) → OrdFormula c k → Bool
  | _, _, .top => true
  | _, _, .bot => false
  | _, env, .eq i j => decide (env i = env j)
  | _, env, .color p i => col (env i) p
  | _, env, .lt i j _ => lt (env i) (env j)
  | _, env, .neg φ => !evalOrd col lt env φ
  | _, env, .conj φ ψ => evalOrd col lt env φ && evalOrd col lt env ψ
  | _, env, .disj φ ψ => evalOrd col lt env φ || evalOrd col lt env ψ
  | _, env, .ex φ => existsFin n (fun x => evalOrd col lt (envCons x env) φ)

/-- Decidable evaluation of a pure order-free graph FO formula. -/
def evalPure {c n : Nat} (col : Fin n → Fin c → Bool) :
    {k : Nat} → (Fin k → Fin n) → PureFormula c k → Bool
  | _, _, .top => true
  | _, _, .bot => false
  | _, env, .eq i j => decide (env i = env j)
  | _, env, .color p i => col (env i) p
  | _, _, .lt _ _ h => absurd h (by decide)
  | _, env, .neg φ => !evalPure col env φ
  | _, env, .conj φ ψ => evalPure col env φ && evalPure col env ψ
  | _, env, .disj φ ψ => evalPure col env φ || evalPure col env ψ
  | _, env, .ex φ => existsFin n (fun x => evalPure col (envCons x env) φ)

def emptyEnv {n : Nat} : Fin 0 → Fin n := Fin.elim0

/-! ## Section 3: Exact Reproduction of LTS Bug E1 vs Repaired Semantics -/

/-- LTS's shadowed semantics: ignores `ord` and hardcodes `stdLinOrd n`. -/
def evalShadowed {c n : Nat} (col : Fin n → Fin c → Bool) (_ord : FinLinOrd n)
    (φ : OrdSentence c) : Bool :=
  evalOrd col (stdLinOrd n).lt emptyEnv φ

/-- LTS's `IsOrderInvariant` under shadowed semantics. -/
def IsOrderInvariantShadowed {c : Nat} (φ : OrdSentence c) : Prop :=
  ∀ (n : Nat) (col : Fin n → Fin c → Bool) (o₁ o₂ : FinLinOrd n),
    evalShadowed col o₁ φ = evalShadowed col o₂ φ

/-- Repaired unshadowed `IsOrderInvariant`: `ord.lt` genuinely enters semantics. -/
def IsOrderInvariant {c : Nat} (φ : OrdSentence c) : Prop :=
  ∀ (n : Nat) (col : Fin n → Fin c → Bool) (o₁ o₂ : FinLinOrd n),
    evalOrd col o₁.lt emptyEnv φ = evalOrd col o₂.lt emptyEnv φ

/-- LTS's witness sentence from `proofs/opg-order-invariant-queries.lean`:
    `∃ x, ∃ y, x < y ∧ color 0 x`. -/
def ltsPhi : OrdSentence 1 :=
  .ex (.ex (.conj (.lt ⟨1, by omega⟩ ⟨0, by omega⟩ rfl) (.color ⟨0, by omega⟩ ⟨1, by omega⟩)))

/-- Theorem 1.1a: Under LTS's shadowed semantics, EVERY sentence is trivially order-invariant. -/
theorem shadowed_semantics_every_sentence_invariant {c : Nat} (φ : OrdSentence c) :
    IsOrderInvariantShadowed φ := by
  intro _ _ _ _
  rfl

/-- Colorings on `Fin 2` matching LTS's `labels₀ = {0}` and `labels₁ = {1}`. -/
def labels0 : Fin 2 → Fin 1 → Bool := fun v _ => decide (v.val = 0)
def labels1 : Fin 2 → Fin 1 → Bool := fun v _ => decide (v.val = 1)

/-- Pure FO formulas are invariant under color-preserving vertex bijections. -/
theorem evalPure_iso {c n m : Nat} {col₁ : Fin n → Fin c → Bool} {col₂ : Fin m → Fin c → Bool}
    (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (hcol : ∀ x p, col₂ (f x) p = col₁ x p) :
    ∀ {k : Nat} (env : Fin k → Fin n) (ψ : PureFormula c k),
      evalPure col₂ (fun i => f (env i)) ψ = evalPure col₁ env ψ := by
  intro k env ψ
  induction ψ with
  | top => rfl
  | bot => rfl
  | eq i j =>
    simp only [evalPure]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have h1 := congrArg g h
      rw [hgf, hgf] at h1
      exact h1
    · intro h; rw [h]
  | color p i =>
    simp only [evalPure]
    exact hcol (env i) p
  | lt _ _ h => exact absurd h (by decide)
  | neg φ ih => simp only [evalPure, ih]
  | conj φ ψ ih₁ ih₂ => simp only [evalPure, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => simp only [evalPure, ih₁, ih₂]
  | ex φ ih =>
    simp only [evalPure]
    apply Bool.eq_iff_iff.mpr
    rw [existsFin_eq_true, existsFin_eq_true]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨g y, ?_⟩
      have hcomp : (fun i => f (envCons (g y) env i)) = envCons y (fun i => f (env i)) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [envCons, hfg]
        | succ j => simp [envCons]
      rw [← hcomp] at hy
      rw [ih] at hy
      exact hy
    · rintro ⟨x, hx⟩
      refine ⟨f x, ?_⟩
      have hcomp : (fun i => f (envCons x env i)) = envCons (f x) (fun i => f (env i)) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [envCons]
        | succ j => simp [envCons]
      rw [← hcomp]
      rw [ih]
      exact hx

/-- Theorem 1.1b: Exact reproduction of LTS's bogus disproof on `Fin 2` under shadowed semantics. -/
theorem shadowed_phi_false_disproof_fin2 :
    IsOrderInvariantShadowed ltsPhi ∧
    ¬ ∃ ψ : PureSentence 1,
        ∀ (n : Nat) (col : Fin n → Fin 1 → Bool) (ord : FinLinOrd n),
          evalShadowed col ord ltsPhi = evalPure col emptyEnv ψ := by
  refine ⟨shadowed_semantics_every_sentence_invariant ltsPhi, ?_⟩
  rintro ⟨ψ, hψ⟩
  have h0 : evalShadowed labels0 (stdLinOrd 2) ltsPhi = true := by decide
  have h1 : evalShadowed labels1 (stdLinOrd 2) ltsPhi = false := by decide
  have hp0 : evalPure labels0 emptyEnv ψ = true := (hψ 2 labels0 (stdLinOrd 2)).symm.trans h0
  have hp1 : evalPure labels1 emptyEnv ψ = false := (hψ 2 labels1 (stdLinOrd 2)).symm.trans h1
  let sw : Fin 2 → Fin 2 := fun x => ⟨1 - x.val, by omega⟩
  have hsw_inv : ∀ x : Fin 2, sw (sw x) = x := by decide
  have hsw_col : ∀ (x : Fin 2) (p : Fin 1), labels1 (sw x) p = labels0 x p := by decide
  have heq := evalPure_iso sw sw hsw_inv hsw_inv hsw_col emptyEnv ψ
  have hempty : (fun i : Fin 0 => sw (emptyEnv i)) = emptyEnv := by funext i; exact Fin.elim0 i
  rw [hempty] at heq
  rw [hp0, hp1] at heq
  exact absurd heq (by decide)

/-- Theorem 1.2: Under REPAIRED unshadowed semantics, LTS's `ltsPhi` is NOT order-invariant! -/
theorem repaired_lts_phi_not_order_invariant : ¬ IsOrderInvariant ltsPhi := by
  intro hinv
  have hdiff := hinv 2 labels0 (stdLinOrd 2) (revLinOrd 2)
  have hstd : evalOrd labels0 (stdLinOrd 2).lt emptyEnv ltsPhi = true := by decide
  have hrev : evalOrd labels0 (revLinOrd 2).lt emptyEnv ltsPhi = false := by decide
  rw [hstd, hrev] at hdiff
  exact absurd hdiff (by decide)

/-! ## Section 4: Isomorphism Invariance & Canonical Color-Sorted Models -/

theorem evalOrd_iso {c n m : Nat}
    {col₁ : Fin n → Fin c → Bool} {lt₁ : Fin n → Fin n → Bool}
    {col₂ : Fin m → Fin c → Bool} {lt₂ : Fin m → Fin m → Bool}
    (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (hcol : ∀ x p, col₂ (f x) p = col₁ x p)
    (hlt : ∀ x y, lt₂ (f x) (f y) = lt₁ x y) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : OrdFormula c k),
      evalOrd col₂ lt₂ (fun i => f (env i)) φ = evalOrd col₁ lt₁ env φ := by
  intro k env φ
  induction φ with
  | top => rfl
  | bot => rfl
  | eq i j =>
    simp only [evalOrd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have h1 := congrArg g h
      rw [hgf, hgf] at h1
      exact h1
    · intro h; rw [h]
  | color p i =>
    simp only [evalOrd]
    exact hcol (env i) p
  | lt i j _ =>
    simp only [evalOrd]
    exact hlt (env i) (env j)
  | neg φ ih => simp only [evalOrd, ih]
  | conj φ ψ ih₁ ih₂ => simp only [evalOrd, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => simp only [evalOrd, ih₁, ih₂]
  | ex φ ih =>
    simp only [evalOrd]
    apply Bool.eq_iff_iff.mpr
    rw [existsFin_eq_true, existsFin_eq_true]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨g y, ?_⟩
      have hcomp : (fun i => f (envCons (g y) env i)) = envCons y (fun i => f (env i)) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [envCons, hfg]
        | succ j => simp [envCons]
      rw [← hcomp] at hy
      rw [ih] at hy
      exact hy
    · rintro ⟨x, hx⟩
      refine ⟨f x, ?_⟩
      have hcomp : (fun i => f (envCons x env i)) = envCons (f x) (fun i => f (env i)) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [envCons]
        | succ j => simp [envCons]
      rw [← hcomp]
      rw [ih]
      exact hx

/-- Bit-encode a Boolean color profile `Fin c → Bool` into `Nat < 2^c`. -/
def encodeBits : (c : Nat) → (Fin c → Bool) → Nat
  | 0, _ => 0
  | c + 1, f => (if f ⟨0, Nat.zero_lt_succ c⟩ then 1 else 0) + 2 * encodeBits c (fun i => f i.succ)

theorem encodeBits_lt (c : Nat) (f : Fin c → Bool) : encodeBits c f < 2 ^ c := by
  induction c with
  | zero => simp [encodeBits]
  | succ c ih =>
    simp only [encodeBits, Nat.pow_succ]
    have h := ih (fun i => f i.succ)
    cases h0 : f ⟨0, Nat.zero_lt_succ c⟩ <;> simp <;> omega

/-- Decode a natural number `t < 2^c` back into a Boolean color profile `Fin c → Bool`. -/
def decodeBit (t : Nat) (p : Nat) : Bool :=
  (t / 2 ^ p) % 2 == 1

theorem decodeBit_encodeBits (c : Nat) (f : Fin c → Bool) (p : Fin c) :
    decodeBit (encodeBits c f) p.val = f p := by
  induction c with
  | zero => exact Fin.elim0 p
  | succ c ih =>
    cases p using Fin.cases with
    | zero =>
      simp only [encodeBits, decodeBit, Fin.val_zero, Nat.pow_zero, Nat.div_one]
      have h0eq : (⟨0, Nat.zero_lt_succ c⟩ : Fin (c + 1)) = 0 := rfl
      rw [h0eq]
      cases h0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]; rfl
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * encodeBits c (fun i => f i.succ)) % 2 = 1 := by omega
        rw [hmod]; rfl
    | succ j =>
      have hstep := ih (fun i => f i.succ) j
      simp only [encodeBits, decodeBit, Fin.val_succ, Nat.pow_succ'] at hstep ⊢
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : ((if f ⟨0, Nat.zero_lt_succ c⟩ then 1 else 0) + 2 * encodeBits c (fun i => f i.succ)) / 2 =
          encodeBits c (fun i => f i.succ) := by
        cases h0 : f ⟨0, Nat.zero_lt_succ c⟩ <;> simp <;> omega
      rw [hdiv]
      exact hstep

theorem encodeBits_decodeBit (c : Nat) (t : Nat) (ht : t < 2 ^ c) :
    encodeBits c (fun p : Fin c => decodeBit t p.val) = t := by
  induction c generalizing t with
  | zero =>
    simp only [Nat.pow_zero] at ht
    simp only [encodeBits]
    omega
  | succ c ih =>
    simp only [Nat.pow_succ] at ht
    simp only [encodeBits]
    have hsucc : (fun i : Fin c => decodeBit t i.succ.val) = (fun i : Fin c => decodeBit (t / 2) i.val) := by
      funext i
      simp only [decodeBit, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have hrec : encodeBits c (fun i : Fin c => decodeBit t i.succ.val) = t / 2 := by
      rw [hsucc]; exact ih (t / 2) (by omega)
    rw [hrec]
    have h0 : decodeBit t 0 = (t % 2 == 1) := by simp [decodeBit]
    change (if decodeBit t 0 then 1 else 0) + 2 * (t / 2) = t
    rw [h0]
    by_cases hodd : t % 2 = 1
    · simp [hodd]; omega
    · have heven : t % 2 = 0 := by omega
      simp [heven]; omega

/-- Atomic color type of vertex `v` in `Fin (2^c)`. -/
def colorType {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) : Fin (2 ^ c) :=
  ⟨encodeBits c (col v), encodeBits_lt c (col v)⟩

/-- Count of vertices in `Fin n` having atomic color type `t`. -/
def colorCount {c n : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c)) : Nat :=
  ((List.finRange n).filter (fun v => decide (colorType col v = t))).length

/-- Sum of block sizes `cnt 0 + ... + cnt (m - 1)`. -/
def sumPrefix {K : Nat} (cnt : Fin K → Nat) : (m : Nat) → m ≤ K → Nat
  | 0, _ => 0
  | m + 1, hm => sumPrefix cnt m (Nat.le_of_succ_le hm) + cnt ⟨m, hm⟩

def sumAll {K : Nat} (cnt : Fin K → Nat) : Nat := sumPrefix cnt K (Nat.le_refl K)

theorem sumPrefix_mono {K : Nat} (cnt : Fin K → Nat) {a b : Nat} (hab : a ≤ b) (hb : b ≤ K) :
    sumPrefix cnt a (Nat.le_trans hab hb) ≤ sumPrefix cnt b hb := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h (Nat.le_of_succ_le hb)
      simp only [sumPrefix]
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem sumPrefix_succ_le {K : Nat} (cnt : Fin K → Nat) (t : Fin K) :
    sumPrefix cnt t.val (Nat.le_of_lt t.isLt) + cnt t ≤ sumAll cnt := by
  have h2 : sumPrefix cnt (t.val + 1) t.isLt ≤ sumPrefix cnt K (Nat.le_refl K) :=
    sumPrefix_mono cnt t.isLt (Nat.le_refl K)
  exact h2

/-- Locate the color block `t < K` and within-block offset `idx < cnt t` of `x < sumPrefix cnt m hm`. -/
def findBlockAux {K : Nat} (cnt : Fin K → Nat) :
    (m : Nat) → (hm : m ≤ K) → (x : Nat) → x < sumPrefix cnt m hm →
      { p : Fin K × Nat // p.1.val < m ∧ p.2 < cnt p.1 ∧
          x = sumPrefix cnt p.1.val (Nat.le_of_lt p.1.isLt) + p.2 }
  | 0, _, _, hx => absurd hx (by simp [sumPrefix])
  | m + 1, hm, x, hx =>
    if hlt : x < sumPrefix cnt m (Nat.le_of_succ_le hm) then
      let r := findBlockAux cnt m (Nat.le_of_succ_le hm) x hlt
      ⟨r.val, Nat.lt_succ_of_lt r.property.1, r.property.2.1, r.property.2.2⟩
    else
      ⟨(⟨m, hm⟩, x - sumPrefix cnt m (Nat.le_of_succ_le hm)),
        Nat.lt_succ_self m,
        by
          dsimp only
          have hx' : x < sumPrefix cnt m (Nat.le_of_succ_le hm) + cnt ⟨m, hm⟩ := hx
          omega,
        by
          dsimp only
          omega⟩

/-- Color block of element `x : Fin (sumAll cnt)` in the canonical sorted model. -/
def blockOf {K : Nat} (cnt : Fin K → Nat) (x : Fin (sumAll cnt)) : Fin K :=
  (findBlockAux cnt K (Nat.le_refl K) x.val x.isLt).val.1

/-- Offset within its color block of element `x : Fin (sumAll cnt)`. -/
def offsetOf {K : Nat} (cnt : Fin K → Nat) (x : Fin (sumAll cnt)) : Nat :=
  (findBlockAux cnt K (Nat.le_refl K) x.val x.isLt).val.2

theorem offsetOf_lt {K : Nat} (cnt : Fin K → Nat) (x : Fin (sumAll cnt)) :
    offsetOf cnt x < cnt (blockOf cnt x) :=
  (findBlockAux cnt K (Nat.le_refl K) x.val x.isLt).property.2.1

theorem val_eq_block_add_offset {K : Nat} (cnt : Fin K → Nat) (x : Fin (sumAll cnt)) :
    x.val = sumPrefix cnt (blockOf cnt x).val (Nat.le_of_lt (blockOf cnt x).isLt) + offsetOf cnt x :=
  (findBlockAux cnt K (Nat.le_refl K) x.val x.isLt).property.2.2

/-- Construct an element of `Fin (sumAll cnt)` from its block `t` and offset `idx < cnt t`. -/
def mkBlockElem {K : Nat} (cnt : Fin K → Nat) (t : Fin K) (idx : Nat) (hidx : idx < cnt t) :
    Fin (sumAll cnt) :=
  ⟨sumPrefix cnt t.val (Nat.le_of_lt t.isLt) + idx,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) (sumPrefix_succ_le cnt t)⟩

theorem block_offset_unique {K : Nat} (cnt : Fin K → Nat)
    {t₁ t₂ : Fin K} {i₁ i₂ : Nat} (hi₁ : i₁ < cnt t₁) (hi₂ : i₂ < cnt t₂)
    (heq : sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) + i₁ =
           sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) + i₂) :
    t₁ = t₂ ∧ i₁ = i₂ := by
  by_cases hlt : t₁.val < t₂.val
  · have hstep : sumPrefix cnt (t₁.val + 1) t₁.isLt ≤ sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) :=
      sumPrefix_mono cnt hlt (Nat.le_of_lt t₂.isLt)
    have hdef : sumPrefix cnt (t₁.val + 1) t₁.isLt = sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) + cnt t₁ := rfl
    omega
  · by_cases hgt : t₂.val < t₁.val
    · have hstep : sumPrefix cnt (t₂.val + 1) t₂.isLt ≤ sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) :=
        sumPrefix_mono cnt hgt (Nat.le_of_lt t₁.isLt)
      have hdef : sumPrefix cnt (t₂.val + 1) t₂.isLt = sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) + cnt t₂ := rfl
      omega
    · have ht : t₁ = t₂ := Fin.ext (by omega)
      subst ht
      exact ⟨rfl, by omega⟩

theorem blockOf_mkBlockElem {K : Nat} (cnt : Fin K → Nat) (t : Fin K) (idx : Nat) (hidx : idx < cnt t) :
    blockOf cnt (mkBlockElem cnt t idx hidx) = t := by
  have h1 := val_eq_block_add_offset cnt (mkBlockElem cnt t idx hidx)
  have h2 : (mkBlockElem cnt t idx hidx).val = sumPrefix cnt t.val (Nat.le_of_lt t.isLt) + idx := rfl
  rw [h2] at h1
  exact (block_offset_unique cnt (offsetOf_lt cnt _) hidx h1.symm).1

theorem offsetOf_mkBlockElem {K : Nat} (cnt : Fin K → Nat) (t : Fin K) (idx : Nat) (hidx : idx < cnt t) :
    offsetOf cnt (mkBlockElem cnt t idx hidx) = idx := by
  have h1 := val_eq_block_add_offset cnt (mkBlockElem cnt t idx hidx)
  have h2 : (mkBlockElem cnt t idx hidx).val = sumPrefix cnt t.val (Nat.le_of_lt t.isLt) + idx := rfl
  rw [h2] at h1
  exact (block_offset_unique cnt (offsetOf_lt cnt _) hidx h1.symm).2

theorem mkBlockElem_lt_iff {K : Nat} (cnt : Fin K → Nat)
    {t₁ t₂ : Fin K} {i₁ i₂ : Nat} (hi₁ : i₁ < cnt t₁) (hi₂ : i₂ < cnt t₂) :
    (mkBlockElem cnt t₁ i₁ hi₁).val < (mkBlockElem cnt t₂ i₂ hi₂).val ↔
      t₁.val < t₂.val ∨ (t₁ = t₂ ∧ i₁ < i₂) := by
  change sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) + i₁ <
      sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) + i₂ ↔ _
  constructor
  · intro h
    by_cases hlt : t₁.val < t₂.val
    · exact Or.inl hlt
    · by_cases hgt : t₂.val < t₁.val
      · have hstep : sumPrefix cnt (t₂.val + 1) t₂.isLt ≤ sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) :=
          sumPrefix_mono cnt hgt (Nat.le_of_lt t₁.isLt)
        have hdef : sumPrefix cnt (t₂.val + 1) t₂.isLt = sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) + cnt t₂ := rfl
        omega
      · have ht : t₁ = t₂ := Fin.ext (by omega)
        subst ht
        exact Or.inr ⟨rfl, by omega⟩
  · rintro (hlt | ⟨rfl, hi⟩)
    · have hstep : sumPrefix cnt (t₁.val + 1) t₁.isLt ≤ sumPrefix cnt t₂.val (Nat.le_of_lt t₂.isLt) :=
        sumPrefix_mono cnt hlt (Nat.le_of_lt t₂.isLt)
      have hdef : sumPrefix cnt (t₁.val + 1) t₁.isLt = sumPrefix cnt t₁.val (Nat.le_of_lt t₁.isLt) + cnt t₁ := rfl
      omega
    · omega

/-- Canonical `c`-coloring on `Fin (sumAll cnt)` for `cnt : Fin (2^c) → Nat`. -/
def canonCol {c : Nat} (cnt : Fin (2 ^ c) → Nat) (x : Fin (sumAll cnt)) (p : Fin c) : Bool :=
  decodeBit (blockOf cnt x).val p.val

/-! ### Explicit Color-Preserving Bijection from Any `c`-Colored Set to `canonCol (colorCount col)` -/

def verticesOfType {c n : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (colorType col v = t))

def rankInType {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => decide (colorType col u = colorType col v) && decide (u.val < v.val))).length

theorem length_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ y ∈ l, q y = true → p y = true) :
    (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have hsub : ∀ y ∈ as, q y = true → p y = true := fun y hy => himp y (List.mem_cons_of_mem a hy)
    have hle := ih hsub
    cases hqa : q a with
    | false =>
      cases hpa : p a <;> simp <;> omega
    | true =>
      have hpa := himp a (List.mem_cons_self ..) hqa
      simp [hpa]
      omega

theorem length_filter_lt_of_mem {α : Type} (l : List α) (p q : α → Bool) {x : α}
    (hx : x ∈ l) (hpx : p x = true) (hqx : q x = false)
    (himp : ∀ y ∈ l, q y = true → p y = true) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.filter_cons]
    have himp' : ∀ y ∈ as, q y = true → p y = true := fun y hy => himp y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hpx, hqx]
      have hle := length_filter_le_of_imp as p q himp'
      simp; omega
    · have hlt := ih hmem himp'
      cases hqa : q a with
      | false =>
        cases hpa : p a <;> simp <;> omega
      | true =>
        have hpa := himp a (List.mem_cons_self ..) hqa
        simp [hpa]
        omega

theorem rankInType_lt_colorCount {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) :
    rankInType col v < colorCount col (colorType col v) := by
  unfold rankInType colorCount
  apply length_filter_lt_of_mem (List.finRange n)
    (fun u => decide (colorType col u = colorType col v))
    (fun u => decide (colorType col u = colorType col v) && decide (u.val < v.val))
    (List.mem_finRange v)
    (by simp)
    (by simp)
  intro y _ hy
  simp only [Bool.and_eq_true] at hy
  exact hy.1

def toCanon {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) : Fin (sumAll (colorCount col)) :=
  mkBlockElem (colorCount col) (colorType col v) (rankInType col v) (rankInType_lt_colorCount col v)

theorem rankInType_strict_mono {c n : Nat} (col : Fin n → Fin c → Bool) {u v : Fin n}
    (ht : colorType col u = colorType col v) (huv : u.val < v.val) :
    rankInType col u < rankInType col v := by
  unfold rankInType
  rw [ht]
  apply length_filter_lt_of_mem (List.finRange n)
    (fun w => decide (colorType col w = colorType col v) && decide (w.val < v.val))
    (fun w => decide (colorType col w = colorType col v) && decide (w.val < u.val))
    (List.mem_finRange u)
    (by simp [ht, huv])
    (by simp)
  intro w _ hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
  exact ⟨hw.1, Nat.lt_trans hw.2 huv⟩

theorem toCanon_injective {c n : Nat} (col : Fin n → Fin c → Bool) :
    ∀ u v : Fin n, toCanon col u = toCanon col v → u = v := by
  intro u v heq
  have hval : (toCanon col u).val = (toCanon col v).val := congrArg Fin.val heq
  change sumPrefix (colorCount col) (colorType col u).val (Nat.le_of_lt (colorType col u).isLt) + rankInType col u =
         sumPrefix (colorCount col) (colorType col v).val (Nat.le_of_lt (colorType col v).isLt) + rankInType col v at hval
  have ⟨ht, hr⟩ := block_offset_unique (colorCount col) (rankInType_lt_colorCount col u)
    (rankInType_lt_colorCount col v) hval
  by_cases hlt : u.val < v.val
  · have := rankInType_strict_mono col ht hlt; omega
  · by_cases hgt : v.val < u.val
    · have := rankInType_strict_mono col ht.symm hgt; omega
    · exact Fin.ext (by omega)

def fromCanon {c n : Nat} (col : Fin n → Fin c → Bool) (x : Fin (sumAll (colorCount col))) : Fin n :=
  let t := blockOf (colorCount col) x
  let idx := offsetOf (colorCount col) x
  let vs := verticesOfType col t
  vs[idx]'(offsetOf_lt (colorCount col) x)

theorem mem_verticesOfType_iff {c n : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c)) (v : Fin n) :
    v ∈ verticesOfType col t ↔ colorType col v = t := by
  unfold verticesOfType
  simp [List.mem_filter, List.mem_finRange]

theorem pairwise_lt_finRange (n : Nat) : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

theorem pairwise_lt_verticesOfType {c n : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c)) :
    (verticesOfType col t).Pairwise (fun a b => a.val < b.val) :=
  (pairwise_lt_finRange n).filter _

theorem filter_eq_nil_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ y ∈ l, p y = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem a hy))

theorem rank_eq_index_in_sorted {α : Type} (l : List α) (f : α → Nat)
    (hsort : l.Pairwise (fun a b => f a < f b)) (i : Nat) (hi : i < l.length) :
    (l.filter (fun u => decide (f u < f l[i]))).length = i := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
    have hcons := List.pairwise_cons.mp hsort
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, Nat.lt_irrefl, decide_false,
                 Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ y ∈ as, decide (f y < f a) = false := by
        intro y hy
        have hlt := hcons.1 y hy
        exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hlt))
      rw [filter_eq_nil_of_all_false as _ hall]
      rfl
    | succ i =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
      have hmem : as[i]'hi' ∈ as := List.getElem_mem hi'
      have hlt : f a < f (as[i]'hi') := hcons.1 _ hmem
      have hdec : decide (f a < f (as[i]'hi')) = true := decide_eq_true hlt
      simp only [hdec, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) (ih hcons.2 i hi')

theorem filter_and_eq_filter_filter {α : Type} (l : List α) (p q : α → Bool) :
    l.filter (fun x => p x && q x) = (l.filter p).filter q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hpa : p a with
    | false =>
      simp only [Bool.false_and]
      exact ih
    | true =>
      cases hqa : q a with
      | false =>
        simp only [Bool.true_and, ↓reduceIte, List.filter_cons, hqa]
        exact ih
      | true =>
        simp only [Bool.true_and, ↓reduceIte, List.filter_cons, hqa]
        exact congrArg (a :: ·) ih

theorem toCanon_fromCanon {c n : Nat} (col : Fin n → Fin c → Bool) (x : Fin (sumAll (colorCount col))) :
    toCanon col (fromCanon col x) = x := by
  let t := blockOf (colorCount col) x
  let idx := offsetOf (colorCount col) x
  have hidx : idx < (verticesOfType col t).length := offsetOf_lt (colorCount col) x
  let v := (verticesOfType col t)[idx]'hidx
  have hv_mem : v ∈ verticesOfType col t := List.getElem_mem hidx
  have htv : colorType col v = t := (mem_verticesOfType_iff col t v).mp hv_mem
  have hrank : rankInType col v = idx := by
    unfold rankInType
    rw [htv, filter_and_eq_filter_filter]
    exact rank_eq_index_in_sorted (verticesOfType col t) Fin.val (pairwise_lt_verticesOfType col t) idx hidx
  apply Fin.ext
  have h1 : (toCanon col (fromCanon col x)).val = sumPrefix (colorCount col) t.val (Nat.le_of_lt t.isLt) + idx := by
    change sumPrefix (colorCount col) (colorType col v).val (Nat.le_of_lt (colorType col v).isLt) + rankInType col v = _
    rw [htv, hrank]
  rw [h1, ← val_eq_block_add_offset (colorCount col) x]

theorem fromCanon_toCanon {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) :
    fromCanon col (toCanon col v) = v :=
  toCanon_injective col _ _ (toCanon_fromCanon col (toCanon col v))

theorem canonCol_toCanon {c n : Nat} (col : Fin n → Fin c → Bool) (v : Fin n) (p : Fin c) :
    canonCol (colorCount col) (toCanon col v) p = col v p := by
  simp only [canonCol, toCanon, blockOf_mkBlockElem, colorType]
  exact decodeBit_encodeBits c (col v) p

/-- Pullback of the canonical color-sorted linear order onto `Fin n`. -/
def canonOrd {c n : Nat} (col : Fin n → Fin c → Bool) : FinLinOrd n where
  lt u v := (stdLinOrd (sumAll (colorCount col))).lt (toCanon col u) (toCanon col v)
  irrefl u := (stdLinOrd _).irrefl (toCanon col u)
  trans u v w := (stdLinOrd _).trans (toCanon col u) (toCanon col v) (toCanon col w)
  total u v hne :=
    (stdLinOrd _).total (toCanon col u) (toCanon col v) (fun heq => hne (toCanon_injective col u v heq))

/-- Any order-invariant sentence on `(col, ord)` equals its evaluation on the canonical block model. -/
theorem evalOrd_eq_canonModel {c n : Nat} (col : Fin n → Fin c → Bool) (ord : FinLinOrd n)
    (φ : OrdSentence c) (hinv : IsOrderInvariant φ) :
    evalOrd col ord.lt emptyEnv φ =
      evalOrd (canonCol (colorCount col)) (stdLinOrd (sumAll (colorCount col))).lt emptyEnv φ := by
  rw [hinv n col ord (canonOrd col)]
  have hiso := evalOrd_iso
    (lt₁ := (canonOrd col).lt)
    (lt₂ := (stdLinOrd (sumAll (colorCount col))).lt)
    (toCanon col) (fromCanon col)
    (toCanon_fromCanon col) (fromCanon_toCanon col)
    (canonCol_toCanon col)
    (fun _ _ => rfl) emptyEnv φ
  have hempty : (fun i : Fin 0 => toCanon col (emptyEnv i)) = emptyEnv := by funext i; exact Fin.elim0 i
  rw [hempty] at hiso
  exact hiso.symm

/-! ## Section 5: Constructive Ehrenfeucht–Fraïssé Back-and-Forth Game on Block Models -/

/-- Threshold `T(q) = 2^(q+1) - 1`, obeying `T(0) = 1` and `T(q+1) = 2 * T(q) + 1`. -/
def efThresh (q : Nat) : Nat := 2 ^ (q + 1) - 1

theorem efThresh_pos (q : Nat) : 1 ≤ efThresh q := by
  unfold efThresh
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have h2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem efThresh_succ (q : Nat) : efThresh (q + 1) = 2 * efThresh q + 1 := by
  unfold efThresh
  have h1 : 1 ≤ 2 ^ (q + 1) := Nat.one_le_pow (q + 1) 2 (by decide)
  have h2 : 2 ^ (q + 2) = 2 * 2 ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Threshold-capped natural equality: either `a = b`, or both `≥ T`. -/
def gapEq (T a b : Nat) : Prop :=
  a = b ∨ (T ≤ a ∧ T ≤ b)

theorem gapEq_mono {T₁ T₂ a b : Nat} (hT : T₁ ≤ T₂) (h : gapEq T₂ a b) : gapEq T₁ a b := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Nat.le_trans hT ha, Nat.le_trans hT hb⟩

theorem gapEq_add {T a₁ a₂ b₁ b₂ : Nat} (ha : gapEq T a₁ a₂) (hb : gapEq T b₁ b₂) :
    gapEq T (a₁ + b₁) (a₂ + b₂) := by
  rcases ha with rfl | ⟨ha₁, ha₂⟩
  · rcases hb with rfl | ⟨hb₁, hb₂⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem gapEq_symm {T a b : Nat} (h : gapEq T a b) : gapEq T b a := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hb, ha⟩

/-- Core 1-step interval splitting lemma. -/
theorem interval_step {T a b m : Nat} (hab : gapEq (2 * T + 1) a b) (hm : m < a) :
    ∃ m' : Nat, m' < b ∧ gapEq T m m' ∧ gapEq T (a - 1 - m) (b - 1 - m') := by
  rcases hab with rfl | ⟨ha, hb⟩
  · exact ⟨m, hm, Or.inl rfl, Or.inl rfl⟩
  · by_cases hL : m < T
    · refine ⟨m, by omega, Or.inl rfl, Or.inr ⟨by omega, by omega⟩⟩
    · by_cases hR : a - 1 - m < T
      · refine ⟨b - 1 - (a - 1 - m), by omega, Or.inr ⟨by omega, by omega⟩, Or.inl (by omega)⟩
      · refine ⟨T, by omega, Or.inr ⟨by omega, Nat.le_refl T⟩, Or.inr ⟨by omega, by omega⟩⟩

/-- `q`-round EF invariant between parallel assignments `env₁, env₂` into two canonical
    color-sorted block models `cnt₁, cnt₂ : Fin K → Nat`. -/
def BlockEF {K k : Nat} (cnt₁ cnt₂ : Fin K → Nat) (q : Nat)
    (env₁ : Fin k → Fin (sumAll cnt₁)) (env₂ : Fin k → Fin (sumAll cnt₂)) : Prop :=
  (∀ t : Fin K, gapEq (efThresh q) (cnt₁ t) (cnt₂ t)) ∧
  (∀ i : Fin k, blockOf cnt₁ (env₁ i) = blockOf cnt₂ (env₂ i)) ∧
  (∀ i : Fin k, gapEq (efThresh q) (offsetOf cnt₁ (env₁ i)) (offsetOf cnt₂ (env₂ i))) ∧
  (∀ i : Fin k, gapEq (efThresh q)
    (cnt₁ (blockOf cnt₁ (env₁ i)) - 1 - offsetOf cnt₁ (env₁ i))
    (cnt₂ (blockOf cnt₂ (env₂ i)) - 1 - offsetOf cnt₂ (env₂ i))) ∧
  (∀ i j : Fin k, blockOf cnt₁ (env₁ i) = blockOf cnt₁ (env₁ j) →
    (offsetOf cnt₁ (env₁ i) < offsetOf cnt₁ (env₁ j) ↔
     offsetOf cnt₂ (env₂ i) < offsetOf cnt₂ (env₂ j)) ∧
    (offsetOf cnt₁ (env₁ i) = offsetOf cnt₁ (env₁ j) ↔
     offsetOf cnt₂ (env₂ i) = offsetOf cnt₂ (env₂ j)) ∧
    (offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ j) →
      gapEq (efThresh q)
        (offsetOf cnt₁ (env₁ j) - offsetOf cnt₁ (env₁ i))
        (offsetOf cnt₂ (env₂ j) - offsetOf cnt₂ (env₂ i))))

theorem blockEF_mono {K k : Nat} {cnt₁ cnt₂ : Fin K → Nat} {q₁ q₂ : Nat}
    (hq : q₁ ≤ q₂) {env₁ : Fin k → Fin (sumAll cnt₁)} {env₂ : Fin k → Fin (sumAll cnt₂)}
    (h : BlockEF cnt₁ cnt₂ q₂ env₁ env₂) : BlockEF cnt₁ cnt₂ q₁ env₁ env₂ := by
  have hT : efThresh q₁ ≤ efThresh q₂ := by
    unfold efThresh
    have hp : 2 ^ (q₁ + 1) ≤ 2 ^ (q₂ + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right hq 1)
    omega
  rcases h with ⟨hcnt, hblk, hL, hR, hpair⟩
  refine ⟨fun t => gapEq_mono hT (hcnt t), hblk, fun i => gapEq_mono hT (hL i),
    fun i => gapEq_mono hT (hR i), fun i j hij => ?_⟩
  rcases hpair i j hij with ⟨hlt, heq, hgap⟩
  exact ⟨hlt, heq, fun hle => gapEq_mono hT (hgap hle)⟩

theorem blockEF_symm {K k : Nat} {cnt₁ cnt₂ : Fin K → Nat} {q : Nat}
    {env₁ : Fin k → Fin (sumAll cnt₁)} {env₂ : Fin k → Fin (sumAll cnt₂)}
    (h : BlockEF cnt₁ cnt₂ q env₁ env₂) : BlockEF cnt₂ cnt₁ q env₂ env₁ := by
  rcases h with ⟨hcnt, hblk, hL, hR, hpair⟩
  refine ⟨fun t => gapEq_symm (hcnt t), fun i => (hblk i).symm,
    fun i => gapEq_symm (hL i), fun i => gapEq_symm (hR i), fun i j hij => ?_⟩
  have hij₁ : blockOf cnt₁ (env₁ i) = blockOf cnt₁ (env₁ j) := by
    rw [hblk i, hblk j]; exact hij
  rcases hpair i j hij₁ with ⟨hlt, heq, hgap⟩
  refine ⟨hlt.symm, heq.symm, fun hle => ?_⟩
  have hle₁ : offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ j) := by
    rcases Nat.lt_or_eq_of_le hle with h1 | h1
    · exact Nat.le_of_lt (hlt.mpr h1)
    · exact Nat.le_of_eq (heq.mpr h1)
  exact gapEq_symm (hgap hle₁)

/-- Recursive maximum-offset selector on a list of indices in block `t` strictly below `m`. -/
def bestPredList {K k : Nat} (cnt₁ : Fin K → Nat) (env₁ : Fin k → Fin (sumAll cnt₁))
    (t : Fin K) (m : Nat) : List (Fin k) → Option (Fin k)
  | [] => none
  | a :: as =>
    match bestPredList cnt₁ env₁ t m as with
    | none =>
      if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m then some a else none
    | some p =>
      if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m ∧
         offsetOf cnt₁ (env₁ p) ≤ offsetOf cnt₁ (env₁ a) then some a else some p

theorem bestPredList_spec {K k : Nat} (cnt₁ : Fin K → Nat) (env₁ : Fin k → Fin (sumAll cnt₁))
    (t : Fin K) (m : Nat) (l : List (Fin k)) :
    match bestPredList cnt₁ env₁ t m l with
    | none => ∀ i ∈ l, blockOf cnt₁ (env₁ i) = t → ¬ offsetOf cnt₁ (env₁ i) < m
    | some p => blockOf cnt₁ (env₁ p) = t ∧ offsetOf cnt₁ (env₁ p) < m ∧
        ∀ i ∈ l, blockOf cnt₁ (env₁ i) = t → offsetOf cnt₁ (env₁ i) < m →
          offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ p) := by
  induction l with
  | nil =>
    intro _ h; cases h
  | cons a as ih =>
    unfold bestPredList
    cases hrec : bestPredList cnt₁ env₁ t m as with
    | none =>
      rw [hrec] at ih
      dsimp only
      by_cases ha : blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m then some a else none) = some a := by
          simp [ha]
        rw [hite]
        refine ⟨ha.1, ha.2, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.le_refl _
        · exact absurd hlt (ih i hmem ht)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m then some a else none) = none := by
          simp [ha]
        rw [hite]
        intro i hi ht hlt
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact ha ⟨ht, hlt⟩
        · exact ih i hmem ht hlt
    | some p =>
      rw [hrec] at ih
      rcases ih with ⟨hp1, hp2, hpmax⟩
      dsimp only
      by_cases ha : blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m ∧
          offsetOf cnt₁ (env₁ p) ≤ offsetOf cnt₁ (env₁ a)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m ∧
            offsetOf cnt₁ (env₁ p) ≤ offsetOf cnt₁ (env₁ a) then some a else some p) = some a := by
          simp [ha]
        rw [hite]
        refine ⟨ha.1, ha.2.1, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.le_refl _
        · exact Nat.le_trans (hpmax i hmem ht hlt) ha.2.2
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ offsetOf cnt₁ (env₁ a) < m ∧
            offsetOf cnt₁ (env₁ p) ≤ offsetOf cnt₁ (env₁ a) then some a else some p) = some p := by
          simp [ha]
        rw [hite]
        refine ⟨hp1, hp2, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · by_cases hle : offsetOf cnt₁ (env₁ p) ≤ offsetOf cnt₁ (env₁ i)
          · exact absurd ⟨ht, hlt, hle⟩ ha
          · omega
        · exact hpmax i hmem ht hlt

/-- Recursive minimum-offset selector on a list of indices in block `t` strictly above `m`. -/
def bestSuccList {K k : Nat} (cnt₁ : Fin K → Nat) (env₁ : Fin k → Fin (sumAll cnt₁))
    (t : Fin K) (m : Nat) : List (Fin k) → Option (Fin k)
  | [] => none
  | a :: as =>
    match bestSuccList cnt₁ env₁ t m as with
    | none =>
      if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) then some a else none
    | some s =>
      if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) ∧
         offsetOf cnt₁ (env₁ a) ≤ offsetOf cnt₁ (env₁ s) then some a else some s

theorem bestSuccList_spec {K k : Nat} (cnt₁ : Fin K → Nat) (env₁ : Fin k → Fin (sumAll cnt₁))
    (t : Fin K) (m : Nat) (l : List (Fin k)) :
    match bestSuccList cnt₁ env₁ t m l with
    | none => ∀ i ∈ l, blockOf cnt₁ (env₁ i) = t → ¬ m < offsetOf cnt₁ (env₁ i)
    | some s => blockOf cnt₁ (env₁ s) = t ∧ m < offsetOf cnt₁ (env₁ s) ∧
        ∀ i ∈ l, blockOf cnt₁ (env₁ i) = t → m < offsetOf cnt₁ (env₁ i) →
          offsetOf cnt₁ (env₁ s) ≤ offsetOf cnt₁ (env₁ i) := by
  induction l with
  | nil =>
    intro _ h; cases h
  | cons a as ih =>
    unfold bestSuccList
    cases hrec : bestSuccList cnt₁ env₁ t m as with
    | none =>
      rw [hrec] at ih
      dsimp only
      by_cases ha : blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) then some a else none) = some a := by
          simp [ha]
        rw [hite]
        refine ⟨ha.1, ha.2, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.le_refl _
        · exact absurd hlt (ih i hmem ht)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) then some a else none) = none := by
          simp [ha]
        rw [hite]
        intro i hi ht hlt
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact ha ⟨ht, hlt⟩
        · exact ih i hmem ht hlt
    | some s =>
      rw [hrec] at ih
      rcases ih with ⟨hs1, hs2, hsmin⟩
      dsimp only
      by_cases ha : blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) ∧
          offsetOf cnt₁ (env₁ a) ≤ offsetOf cnt₁ (env₁ s)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) ∧
            offsetOf cnt₁ (env₁ a) ≤ offsetOf cnt₁ (env₁ s) then some a else some s) = some a := by
          simp [ha]
        rw [hite]
        refine ⟨ha.1, ha.2.1, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.le_refl _
        · exact Nat.le_trans ha.2.2 (hsmin i hmem ht hlt)
      · have hite : (if blockOf cnt₁ (env₁ a) = t ∧ m < offsetOf cnt₁ (env₁ a) ∧
            offsetOf cnt₁ (env₁ a) ≤ offsetOf cnt₁ (env₁ s) then some a else some s) = some s := by
          simp [ha]
        rw [hite]
        refine ⟨hs1, hs2, fun i hi ht hlt => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · by_cases hle : offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ s)
          · exact absurd ⟨ht, hlt, hle⟩ ha
          · omega
        · exact hsmin i hmem ht hlt

def findEqPebble {K k : Nat} (cnt₁ : Fin K → Nat) (env₁ : Fin k → Fin (sumAll cnt₁))
    (x : Fin (sumAll cnt₁)) : Option (Fin k) :=
  (List.finRange k).find? (fun i => decide (env₁ i = x))

/-- One-round forth step of the constructive Ehrenfeucht–Fraïssé game on canonical block models. -/
theorem blockEF_forth {K k : Nat} {cnt₁ cnt₂ : Fin K → Nat} {q : Nat}
    {env₁ : Fin k → Fin (sumAll cnt₁)} {env₂ : Fin k → Fin (sumAll cnt₂)}
    (hef : BlockEF cnt₁ cnt₂ (q + 1) env₁ env₂) (x : Fin (sumAll cnt₁)) :
    ∃ y : Fin (sumAll cnt₂), BlockEF cnt₁ cnt₂ q (envCons x env₁) (envCons y env₂) := by
  have hef_q := blockEF_mono (Nat.le_succ q) hef
  rcases hef with ⟨hcnt, hblk, hL, hR, hpair⟩
  have hTsucc : efThresh (q + 1) = 2 * efThresh q + 1 := efThresh_succ q
  have hTle : efThresh q ≤ efThresh (q + 1) := by omega
  have hT1 : 1 ≤ efThresh q := efThresh_pos q
  let t := blockOf cnt₁ x
  let m := offsetOf cnt₁ x
  have hm : m < cnt₁ t := offsetOf_lt cnt₁ x
  cases hfeq : findEqPebble cnt₁ env₁ x with
  | some i₀ =>
    have hi₀ : env₁ i₀ = x := by
      unfold findEqPebble at hfeq
      have h := List.find?_some hfeq
      simp only [decide_eq_true_eq] at h
      exact h
    refine ⟨env₂ i₀, ?_⟩
    rcases hef_q with ⟨hcnt_q, hblk_q, hL_q, hR_q, hpair_q⟩
    refine ⟨hcnt_q, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp only [envCons, ← hi₀]; exact hblk_q i₀
      | succ j => exact hblk_q j
    · intro i
      cases i using Fin.cases with
      | zero => simp only [envCons, ← hi₀]; exact hL_q i₀
      | succ j => exact hL_q j
    · intro i
      cases i using Fin.cases with
      | zero => simp only [envCons, ← hi₀]; exact hR_q i₀
      | succ j => exact hR_q j
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          exact ⟨⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩,
                 ⟨fun _ => rfl, fun _ => rfl⟩,
                 fun _ => Or.inl (by rw [Nat.sub_self, Nat.sub_self])⟩
        | succ j' =>
          simp only [envCons, ← hi₀] at hij ⊢
          exact hpair_q i₀ j' hij
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [envCons, ← hi₀] at hij ⊢
          exact hpair_q i' i₀ hij
        | succ j' =>
          exact hpair_q i' j' hij
  | none =>
    have hneq : ∀ i : Fin k, env₁ i ≠ x := by
      intro i heq
      unfold findEqPebble at hfeq
      have h := List.find?_eq_none.mp hfeq i (List.mem_finRange i)
      simp [heq] at h
    have hneq_off : ∀ i : Fin k, blockOf cnt₁ (env₁ i) = t → offsetOf cnt₁ (env₁ i) ≠ m := by
      intro i hbi hoi
      apply hneq i
      apply Fin.ext
      rw [val_eq_block_add_offset cnt₁ (env₁ i), val_eq_block_add_offset cnt₁ x, hbi, hoi]
    have finish : ∀ (m' : Nat) (hm' : m' < cnt₂ t),
        gapEq (efThresh q) m m' →
        gapEq (efThresh q) (cnt₁ t - 1 - m) (cnt₂ t - 1 - m') →
        (∀ i : Fin k, blockOf cnt₁ (env₁ i) = t →
          (offsetOf cnt₁ (env₁ i) < m ↔ offsetOf cnt₂ (env₂ i) < m') ∧
          (offsetOf cnt₁ (env₁ i) < m → gapEq (efThresh q) (m - offsetOf cnt₁ (env₁ i)) (m' - offsetOf cnt₂ (env₂ i))) ∧
          (m < offsetOf cnt₁ (env₁ i) → gapEq (efThresh q) (offsetOf cnt₁ (env₁ i) - m) (offsetOf cnt₂ (env₂ i) - m'))) →
        ∃ y : Fin (sumAll cnt₂), BlockEF cnt₁ cnt₂ q (envCons x env₁) (envCons y env₂) := by
      intro m' hm' hLm' hRm' hrel
      let y := mkBlockElem cnt₂ t m' hm'
      have hyb : blockOf cnt₂ y = t := blockOf_mkBlockElem cnt₂ t m' hm'
      have hyo : offsetOf cnt₂ y = m' := offsetOf_mkBlockElem cnt₂ t m' hm'
      rcases hef_q with ⟨hcnt_q, hblk_q, hL_q, hR_q, hpair_q⟩
      refine ⟨y, hcnt_q, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => change blockOf cnt₁ x = blockOf cnt₂ y; rw [hyb]
        | succ j => exact hblk_q j
      · intro i
        cases i using Fin.cases with
        | zero => change gapEq (efThresh q) m (offsetOf cnt₂ y); rw [hyo]; exact hLm'
        | succ j => exact hL_q j
      · intro i
        cases i using Fin.cases with
        | zero =>
          change gapEq (efThresh q) (cnt₁ (blockOf cnt₁ x) - 1 - m) (cnt₂ (blockOf cnt₂ y) - 1 - offsetOf cnt₂ y)
          rw [hyb, hyo]; exact hRm'
        | succ j => exact hR_q j
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
          exact ⟨⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩,
                 ⟨fun _ => rfl, fun _ => rfl⟩,
                 fun _ => Or.inl (by rw [Nat.sub_self, Nat.sub_self])⟩
          | succ j' =>
            change blockOf cnt₁ x = blockOf cnt₁ (env₁ j') at hij
            have hbj : blockOf cnt₁ (env₁ j') = t := hij.symm
            rcases hrel j' hbj with ⟨hord, _, hgt⟩
            have hne1 : m ≠ offsetOf cnt₁ (env₁ j') := (hneq_off j' hbj).symm
            have hne2 : m' ≠ offsetOf cnt₂ (env₂ j') := by
              intro heq
              by_cases h1 : offsetOf cnt₁ (env₁ j') < m
              · have := hord.mp h1; omega
              · have h2 : m < offsetOf cnt₁ (env₁ j') := by omega
                rcases hgt h2 with heq' | ⟨_, hge⟩ <;> omega
            change (m < offsetOf cnt₁ (env₁ j') ↔ offsetOf cnt₂ y < offsetOf cnt₂ (env₂ j')) ∧
                   (m = offsetOf cnt₁ (env₁ j') ↔ offsetOf cnt₂ y = offsetOf cnt₂ (env₂ j')) ∧
                   (m ≤ offsetOf cnt₁ (env₁ j') → gapEq (efThresh q) (offsetOf cnt₁ (env₁ j') - m) (offsetOf cnt₂ (env₂ j') - offsetOf cnt₂ y))
            rw [hyo]
            refine ⟨?_, ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩, fun hle => hgt (by omega)⟩
            constructor
            · intro hlt
              by_cases hlt2 : m' < offsetOf cnt₂ (env₂ j')
              · exact hlt2
              · have hrev : offsetOf cnt₂ (env₂ j') < m' := by omega
                have := hord.mpr hrev; omega
            · intro hlt2
              by_cases hlt1 : m < offsetOf cnt₁ (env₁ j')
              · exact hlt1
              · have hrev : offsetOf cnt₁ (env₁ j') < m := by omega
                have := hord.mp hrev; omega
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            change blockOf cnt₁ (env₁ i') = t at hij
            rcases hrel i' hij with ⟨hord, hlt_g, hgt_g⟩
            have hne1 : offsetOf cnt₁ (env₁ i') ≠ m := hneq_off i' hij
            have hne2 : offsetOf cnt₂ (env₂ i') ≠ m' := by
              intro heq
              by_cases h1 : offsetOf cnt₁ (env₁ i') < m
              · have := hord.mp h1; omega
              · have h2 : m < offsetOf cnt₁ (env₁ i') := by omega
                rcases hgt_g h2 with heq' | ⟨_, hge⟩ <;> omega
            change (offsetOf cnt₁ (env₁ i') < m ↔ offsetOf cnt₂ (env₂ i') < offsetOf cnt₂ y) ∧
                   (offsetOf cnt₁ (env₁ i') = m ↔ offsetOf cnt₂ (env₂ i') = offsetOf cnt₂ y) ∧
                   (offsetOf cnt₁ (env₁ i') ≤ m → gapEq (efThresh q) (m - offsetOf cnt₁ (env₁ i')) (offsetOf cnt₂ y - offsetOf cnt₂ (env₂ i')))
            rw [hyo]
            exact ⟨hord, ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩, fun hle => hlt_g (by omega)⟩
          | succ j' => exact hpair_q i' j' hij
    have hpspec := bestPredList_spec cnt₁ env₁ t m (List.finRange k)
    have hsspec := bestSuccList_spec cnt₁ env₁ t m (List.finRange k)
    cases hbp : bestPredList cnt₁ env₁ t m (List.finRange k) with
    | none =>
      rw [hbp] at hpspec
      cases hbs : bestSuccList cnt₁ env₁ t m (List.finRange k) with
      | none =>
        rw [hbs] at hsspec
        have hcnt_t := hcnt t
        rw [hTsucc] at hcnt_t
        obtain ⟨m', hm', hLm', hRm'⟩ := interval_step hcnt_t hm
        refine finish m' hm' hLm' hRm' (fun i hbi => ?_)
        exfalso
        have h1 := hpspec i (List.mem_finRange i) hbi
        have h2 := hsspec i (List.mem_finRange i) hbi
        have h3 := hneq_off i hbi
        omega
      | some s =>
        rw [hbs] at hsspec
        rcases hsspec with ⟨hsb, hsm, hsmin⟩
        have hsL := hL s
        rw [hTsucc] at hsL
        obtain ⟨m', hm'_lt, hLm', hdm'⟩ := interval_step hsL hsm
        have hsb2 : blockOf cnt₂ (env₂ s) = t := (hblk s).symm.trans hsb
        have hs_lt2 : offsetOf cnt₂ (env₂ s) < cnt₂ t := by rw [← hsb2]; exact offsetOf_lt cnt₂ (env₂ s)
        have hm' : m' < cnt₂ t := Nat.lt_trans hm'_lt hs_lt2
        have hgap_s : gapEq (efThresh q) (offsetOf cnt₁ (env₁ s) - m) (offsetOf cnt₂ (env₂ s) - m') := by
          have h1 := gapEq_add hdm' (Or.inl rfl : gapEq (efThresh q) 1 1)
          have he1 : offsetOf cnt₁ (env₁ s) - 1 - m + 1 = offsetOf cnt₁ (env₁ s) - m := by omega
          have he2 : offsetOf cnt₂ (env₂ s) - 1 - m' + 1 = offsetOf cnt₂ (env₂ s) - m' := by omega
          rw [he1, he2] at h1
          exact h1
        have hRm' : gapEq (efThresh q) (cnt₁ t - 1 - m) (cnt₂ t - 1 - m') := by
          have hsR_q := gapEq_mono hTle (hR s)
          rw [hsb, hsb2] at hsR_q
          have hsum := gapEq_add hgap_s hsR_q
          have hs1 : offsetOf cnt₁ (env₁ s) - m + (cnt₁ t - 1 - offsetOf cnt₁ (env₁ s)) = cnt₁ t - 1 - m := by
            have := offsetOf_lt cnt₁ (env₁ s); rw [hsb] at this; omega
          have hs2 : offsetOf cnt₂ (env₂ s) - m' + (cnt₂ t - 1 - offsetOf cnt₂ (env₂ s)) = cnt₂ t - 1 - m' := by omega
          rw [hs1, hs2] at hsum
          exact hsum
        refine finish m' hm' hLm' hRm' (fun i hbi => ?_)
        have hnotlt : ¬ offsetOf cnt₁ (env₁ i) < m := hpspec i (List.mem_finRange i) hbi
        have hne_i := hneq_off i hbi
        have hgt_i : m < offsetOf cnt₁ (env₁ i) := by omega
        have hs_le_i : offsetOf cnt₁ (env₁ s) ≤ offsetOf cnt₁ (env₁ i) := hsmin i (List.mem_finRange i) hbi hgt_i
        have hp_si := hpair s i (hsb.trans hbi.symm)
        have hs_le_i2 : offsetOf cnt₂ (env₂ s) ≤ offsetOf cnt₂ (env₂ i) := by
          rcases Nat.lt_or_eq_of_le hs_le_i with h1 | h1
          · exact Nat.le_of_lt (hp_si.1.mp h1)
          · exact Nat.le_of_eq (hp_si.2.1.mp h1)
        have hnotlt2 : ¬ offsetOf cnt₂ (env₂ i) < m' := by omega
        refine ⟨⟨fun h => absurd h hnotlt, fun h => absurd h hnotlt2⟩, fun h => absurd h hnotlt, fun _ => ?_⟩
        have hgap_si := gapEq_mono hTle (hp_si.2.2 hs_le_i)
        have hsum := gapEq_add hgap_s hgap_si
        have hs1 : offsetOf cnt₁ (env₁ s) - m + (offsetOf cnt₁ (env₁ i) - offsetOf cnt₁ (env₁ s)) = offsetOf cnt₁ (env₁ i) - m := by omega
        have hs2 : offsetOf cnt₂ (env₂ s) - m' + (offsetOf cnt₂ (env₂ i) - offsetOf cnt₂ (env₂ s)) = offsetOf cnt₂ (env₂ i) - m' := by omega
        rw [hs1, hs2] at hsum
        exact hsum
    | some p =>
      rw [hbp] at hpspec
      rcases hpspec with ⟨hpb, hpm, hpmax⟩
      have hpb2 : blockOf cnt₂ (env₂ p) = t := (hblk p).symm.trans hpb
      have hp_lt1 : offsetOf cnt₁ (env₁ p) < cnt₁ t := by rw [← hpb]; exact offsetOf_lt cnt₁ (env₁ p)
      have hp_lt2 : offsetOf cnt₂ (env₂ p) < cnt₂ t := by rw [← hpb2]; exact offsetOf_lt cnt₂ (env₂ p)
      cases hbs : bestSuccList cnt₁ env₁ t m (List.finRange k) with
      | none =>
        rw [hbs] at hsspec
        have hpR := hR p
        rw [hpb, hpb2, hTsucc] at hpR
        have hdm_lt : m - offsetOf cnt₁ (env₁ p) - 1 < cnt₁ t - 1 - offsetOf cnt₁ (env₁ p) := by omega
        obtain ⟨d', hd'_lt, hLd', hRd'⟩ := interval_step hpR hdm_lt
        let m' := offsetOf cnt₂ (env₂ p) + 1 + d'
        have hm' : m' < cnt₂ t := by omega
        have hgap_p : gapEq (efThresh q) (m - offsetOf cnt₁ (env₁ p)) (m' - offsetOf cnt₂ (env₂ p)) := by
          have h1 := gapEq_add hLd' (Or.inl rfl : gapEq (efThresh q) 1 1)
          have he1 : m - offsetOf cnt₁ (env₁ p) - 1 + 1 = m - offsetOf cnt₁ (env₁ p) := by omega
          have he2 : d' + 1 = m' - offsetOf cnt₂ (env₂ p) := by omega
          rw [he1, he2] at h1
          exact h1
        have hLm' : gapEq (efThresh q) m m' := by
          have hpL_q := gapEq_mono hTle (hL p)
          have hsum := gapEq_add hpL_q hgap_p
          have hs1 : offsetOf cnt₁ (env₁ p) + (m - offsetOf cnt₁ (env₁ p)) = m := by omega
          have hs2 : offsetOf cnt₂ (env₂ p) + (m' - offsetOf cnt₂ (env₂ p)) = m' := by omega
          rw [hs1, hs2] at hsum
          exact hsum
        have hRm' : gapEq (efThresh q) (cnt₁ t - 1 - m) (cnt₂ t - 1 - m') := by
          have he1 : cnt₁ t - 1 - offsetOf cnt₁ (env₁ p) - 1 - (m - offsetOf cnt₁ (env₁ p) - 1) = cnt₁ t - 1 - m := by omega
          have he2 : cnt₂ t - 1 - offsetOf cnt₂ (env₂ p) - 1 - d' = cnt₂ t - 1 - m' := by omega
          rw [he1, he2] at hRd'
          exact hRd'
        refine finish m' hm' hLm' hRm' (fun i hbi => ?_)
        have hnotgt : ¬ m < offsetOf cnt₁ (env₁ i) := hsspec i (List.mem_finRange i) hbi
        have hne_i := hneq_off i hbi
        have hlt_i : offsetOf cnt₁ (env₁ i) < m := by omega
        have hi_le_p : offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ p) := hpmax i (List.mem_finRange i) hbi hlt_i
        have hp_ip := hpair i p (hbi.trans hpb.symm)
        have hi_le_p2 : offsetOf cnt₂ (env₂ i) ≤ offsetOf cnt₂ (env₂ p) := by
          rcases Nat.lt_or_eq_of_le hi_le_p with h1 | h1
          · exact Nat.le_of_lt (hp_ip.1.mp h1)
          · exact Nat.le_of_eq (hp_ip.2.1.mp h1)
        have hlt_i2 : offsetOf cnt₂ (env₂ i) < m' := by omega
        refine ⟨⟨fun _ => hlt_i2, fun _ => hlt_i⟩, fun _ => ?_, fun h => absurd h hnotgt⟩
        have hgap_ip := gapEq_mono hTle (hp_ip.2.2 hi_le_p)
        have hsum := gapEq_add hgap_ip hgap_p
        have hs1 : offsetOf cnt₁ (env₁ p) - offsetOf cnt₁ (env₁ i) + (m - offsetOf cnt₁ (env₁ p)) = m - offsetOf cnt₁ (env₁ i) := by omega
        have hs2 : offsetOf cnt₂ (env₂ p) - offsetOf cnt₂ (env₂ i) + (m' - offsetOf cnt₂ (env₂ p)) = m' - offsetOf cnt₂ (env₂ i) := by omega
        rw [hs1, hs2] at hsum
        exact hsum
      | some s =>
        rw [hbs] at hsspec
        rcases hsspec with ⟨hsb, hsm, hsmin⟩
        have hsb2 : blockOf cnt₂ (env₂ s) = t := (hblk s).symm.trans hsb
        have hs_lt1 : offsetOf cnt₁ (env₁ s) < cnt₁ t := by rw [← hsb]; exact offsetOf_lt cnt₁ (env₁ s)
        have hs_lt2 : offsetOf cnt₂ (env₂ s) < cnt₂ t := by rw [← hsb2]; exact offsetOf_lt cnt₂ (env₂ s)
        have hp_ps := hpair p s (hpb.trans hsb.symm)
        have hps_lt1 : offsetOf cnt₁ (env₁ p) < offsetOf cnt₁ (env₁ s) := Nat.lt_trans hpm hsm
        have hps_lt2 : offsetOf cnt₂ (env₂ p) < offsetOf cnt₂ (env₂ s) := hp_ps.1.mp hps_lt1
        have hgap_ps_full := hp_ps.2.2 (Nat.le_of_lt hps_lt1)
        rw [hTsucc] at hgap_ps_full
        have hbetween : ∃ m' : Nat,
            offsetOf cnt₂ (env₂ p) < m' ∧ m' < offsetOf cnt₂ (env₂ s) ∧
            gapEq (efThresh q) (m - offsetOf cnt₁ (env₁ p)) (m' - offsetOf cnt₂ (env₂ p)) ∧
            gapEq (efThresh q) (offsetOf cnt₁ (env₁ s) - m) (offsetOf cnt₂ (env₂ s) - m') := by
          rcases hgap_ps_full with heq | ⟨ha, hb⟩
          · refine ⟨offsetOf cnt₂ (env₂ p) + (m - offsetOf cnt₁ (env₁ p)), by omega, by omega,
              Or.inl (by omega), Or.inl (by omega)⟩
          · by_cases hLcase : m - offsetOf cnt₁ (env₁ p) < efThresh q
            · refine ⟨offsetOf cnt₂ (env₂ p) + (m - offsetOf cnt₁ (env₁ p)), by omega, by omega,
                Or.inl (by omega), Or.inr ⟨by omega, by omega⟩⟩
            · by_cases hRcase : offsetOf cnt₁ (env₁ s) - m < efThresh q
              · refine ⟨offsetOf cnt₂ (env₂ s) - (offsetOf cnt₁ (env₁ s) - m), by omega, by omega,
                  Or.inr ⟨by omega, by omega⟩, Or.inl (by omega)⟩
              · refine ⟨offsetOf cnt₂ (env₂ p) + efThresh q, by omega, by omega,
                  Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        obtain ⟨m', hpm', hm's, hgap_p, hgap_s⟩ := hbetween
        have hm' : m' < cnt₂ t := Nat.lt_trans hm's hs_lt2
        have hLm' : gapEq (efThresh q) m m' := by
          have hpL_q := gapEq_mono hTle (hL p)
          have hsum := gapEq_add hpL_q hgap_p
          have hs1 : offsetOf cnt₁ (env₁ p) + (m - offsetOf cnt₁ (env₁ p)) = m := by omega
          have hs2 : offsetOf cnt₂ (env₂ p) + (m' - offsetOf cnt₂ (env₂ p)) = m' := by omega
          rw [hs1, hs2] at hsum
          exact hsum
        have hRm' : gapEq (efThresh q) (cnt₁ t - 1 - m) (cnt₂ t - 1 - m') := by
          have hsR_q := gapEq_mono hTle (hR s)
          rw [hsb, hsb2] at hsR_q
          have hsum := gapEq_add hgap_s hsR_q
          have hs1 : offsetOf cnt₁ (env₁ s) - m + (cnt₁ t - 1 - offsetOf cnt₁ (env₁ s)) = cnt₁ t - 1 - m := by omega
          have hs2 : offsetOf cnt₂ (env₂ s) - m' + (cnt₂ t - 1 - offsetOf cnt₂ (env₂ s)) = cnt₂ t - 1 - m' := by omega
          rw [hs1, hs2] at hsum
          exact hsum
        refine finish m' hm' hLm' hRm' (fun i hbi => ?_)
        by_cases hilt : offsetOf cnt₁ (env₁ i) < m
        · have hi_le_p : offsetOf cnt₁ (env₁ i) ≤ offsetOf cnt₁ (env₁ p) := hpmax i (List.mem_finRange i) hbi hilt
          have hp_ip := hpair i p (hbi.trans hpb.symm)
          have hi_le_p2 : offsetOf cnt₂ (env₂ i) ≤ offsetOf cnt₂ (env₂ p) := by
            rcases Nat.lt_or_eq_of_le hi_le_p with h1 | h1
            · exact Nat.le_of_lt (hp_ip.1.mp h1)
            · exact Nat.le_of_eq (hp_ip.2.1.mp h1)
          have hilt2 : offsetOf cnt₂ (env₂ i) < m' := by omega
          refine ⟨⟨fun _ => hilt2, fun _ => hilt⟩, fun _ => ?_, fun h => absurd (Nat.lt_trans hilt h) (Nat.lt_irrefl _)⟩
          have hgap_ip := gapEq_mono hTle (hp_ip.2.2 hi_le_p)
          have hsum := gapEq_add hgap_ip hgap_p
          have hs1 : offsetOf cnt₁ (env₁ p) - offsetOf cnt₁ (env₁ i) + (m - offsetOf cnt₁ (env₁ p)) = m - offsetOf cnt₁ (env₁ i) := by omega
          have hs2 : offsetOf cnt₂ (env₂ p) - offsetOf cnt₂ (env₂ i) + (m' - offsetOf cnt₂ (env₂ p)) = m' - offsetOf cnt₂ (env₂ i) := by omega
          rw [hs1, hs2] at hsum
          exact hsum
        · have hne_i := hneq_off i hbi
          have higt : m < offsetOf cnt₁ (env₁ i) := by omega
          have hs_le_i : offsetOf cnt₁ (env₁ s) ≤ offsetOf cnt₁ (env₁ i) := hsmin i (List.mem_finRange i) hbi higt
          have hp_si := hpair s i (hsb.trans hbi.symm)
          have hs_le_i2 : offsetOf cnt₂ (env₂ s) ≤ offsetOf cnt₂ (env₂ i) := by
            rcases Nat.lt_or_eq_of_le hs_le_i with h1 | h1
            · exact Nat.le_of_lt (hp_si.1.mp h1)
            · exact Nat.le_of_eq (hp_si.2.1.mp h1)
          have hnotlt2 : ¬ offsetOf cnt₂ (env₂ i) < m' := by omega
          refine ⟨⟨fun h => absurd h hilt, fun h => absurd h hnotlt2⟩, fun h => absurd h hilt, fun _ => ?_⟩
          have hgap_si := gapEq_mono hTle (hp_si.2.2 hs_le_i)
          have hsum := gapEq_add hgap_s hgap_si
          have hs1 : offsetOf cnt₁ (env₁ s) - m + (offsetOf cnt₁ (env₁ i) - offsetOf cnt₁ (env₁ s)) = offsetOf cnt₁ (env₁ i) - m := by omega
          have hs2 : offsetOf cnt₂ (env₂ s) - m' + (offsetOf cnt₂ (env₂ i) - offsetOf cnt₂ (env₂ s)) = offsetOf cnt₂ (env₂ i) - m' := by omega
          rw [hs1, hs2] at hsum
          exact hsum

/-- Ehrenfeucht–Fraïssé Adequacy Theorem: `BlockEF cnt₁ cnt₂ q env₁ env₂` implies identical
    evaluation on every `OrdFormula c k` of quantifier rank `≤ q`. -/
theorem evalOrd_eq_of_blockEF {c : Nat} {cnt₁ cnt₂ : Fin (2 ^ c) → Nat} :
    ∀ {k : Nat} (φ : OrdFormula c k) {q : Nat}
      (_hq : φ.qrank ≤ q)
      {env₁ : Fin k → Fin (sumAll cnt₁)} {env₂ : Fin k → Fin (sumAll cnt₂)},
      BlockEF cnt₁ cnt₂ q env₁ env₂ →
      evalOrd (canonCol cnt₁) (stdLinOrd (sumAll cnt₁)).lt env₁ φ =
      evalOrd (canonCol cnt₂) (stdLinOrd (sumAll cnt₂)).lt env₂ φ := by
  intro k φ
  induction φ with
  | top => intros; rfl
  | bot => intros; rfl
  | eq i j =>
    intro q _ env₁ env₂ hef
    rcases hef with ⟨_, hblk, _, _, hpair⟩
    simp only [evalOrd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have hbi : blockOf cnt₁ (env₁ i) = blockOf cnt₁ (env₁ j) := by rw [h]
      have ho : offsetOf cnt₁ (env₁ i) = offsetOf cnt₁ (env₁ j) := by rw [h]
      have ho2 := (hpair i j hbi).2.1.mp ho
      have hb2 : blockOf cnt₂ (env₂ i) = blockOf cnt₂ (env₂ j) := by
        rw [← hblk i, ← hblk j, hbi]
      apply Fin.ext
      rw [val_eq_block_add_offset cnt₂ (env₂ i), val_eq_block_add_offset cnt₂ (env₂ j), hb2, ho2]
    · intro h
      have hb2 : blockOf cnt₂ (env₂ i) = blockOf cnt₂ (env₂ j) := by rw [h]
      have hbi : blockOf cnt₁ (env₁ i) = blockOf cnt₁ (env₁ j) := by
        rw [hblk i, hblk j, hb2]
      have ho2 : offsetOf cnt₂ (env₂ i) = offsetOf cnt₂ (env₂ j) := by rw [h]
      have ho := (hpair i j hbi).2.1.mpr ho2
      apply Fin.ext
      rw [val_eq_block_add_offset cnt₁ (env₁ i), val_eq_block_add_offset cnt₁ (env₁ j), hbi, ho]
  | color p i =>
    intro q _ env₁ env₂ hef
    rcases hef with ⟨_, hblk, _, _, _⟩
    simp only [evalOrd, canonCol, hblk i]
  | lt i j _ =>
    intro q _ env₁ env₂ hef
    rcases hef with ⟨_, hblk, _, _, hpair⟩
    simp only [evalOrd, stdLinOrd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hx1 : (env₁ i).val = (mkBlockElem cnt₁ (blockOf cnt₁ (env₁ i)) (offsetOf cnt₁ (env₁ i)) (offsetOf_lt cnt₁ (env₁ i))).val :=
      val_eq_block_add_offset cnt₁ (env₁ i)
    have hy1 : (env₁ j).val = (mkBlockElem cnt₁ (blockOf cnt₁ (env₁ j)) (offsetOf cnt₁ (env₁ j)) (offsetOf_lt cnt₁ (env₁ j))).val :=
      val_eq_block_add_offset cnt₁ (env₁ j)
    have hx2 : (env₂ i).val = (mkBlockElem cnt₂ (blockOf cnt₂ (env₂ i)) (offsetOf cnt₂ (env₂ i)) (offsetOf_lt cnt₂ (env₂ i))).val :=
      val_eq_block_add_offset cnt₂ (env₂ i)
    have hy2 : (env₂ j).val = (mkBlockElem cnt₂ (blockOf cnt₂ (env₂ j)) (offsetOf cnt₂ (env₂ j)) (offsetOf_lt cnt₂ (env₂ j))).val :=
      val_eq_block_add_offset cnt₂ (env₂ j)
    rw [hx1, hy1, hx2, hy2, mkBlockElem_lt_iff, mkBlockElem_lt_iff]
    rw [← hblk i, ← hblk j]
    constructor
    · rintro (hlt | ⟨hb, ho⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨hb, (hpair i j hb).1.mp ho⟩
    · rintro (hlt | ⟨hb, ho⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨hb, (hpair i j hb).1.mpr ho⟩
  | neg φ ih =>
    intro q hq env₁ env₂ hef
    simp only [evalOrd, ih hq hef]
  | conj φ ψ ih₁ ih₂ =>
    intro q hq env₁ env₂ hef
    simp only [FOFormula.qrank] at hq
    simp only [evalOrd, ih₁ (Nat.le_trans (Nat.le_max_left ..) hq) hef,
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hq) hef]
  | disj φ ψ ih₁ ih₂ =>
    intro q hq env₁ env₂ hef
    simp only [FOFormula.qrank] at hq
    simp only [evalOrd, ih₁ (Nat.le_trans (Nat.le_max_left ..) hq) hef,
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hq) hef]
  | ex φ ih =>
    intro q hq env₁ env₂ hef
    simp only [FOFormula.qrank] at hq
    cases q with
    | zero => omega
    | succ q' =>
      have hq' : φ.qrank ≤ q' := by omega
      simp only [evalOrd]
      apply Bool.eq_iff_iff.mpr
      rw [existsFin_eq_true, existsFin_eq_true]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hef'⟩ := blockEF_forth hef x
        exact ⟨y, (ih hq' hef').symm.trans hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hef'⟩ := blockEF_forth (blockEF_symm hef) y
        exact ⟨x, (ih hq' (blockEF_symm hef')).trans hy⟩

/-- Capping counts at `T = efThresh (φ.qrank)` preserves sentence truth value on canonical block models. -/
def capCounts {K : Nat} (T : Nat) (cnt : Fin K → Nat) : Fin K → Nat :=
  fun t => min (cnt t) T

theorem evalOrd_canon_eq_capped {c : Nat} (cnt : Fin (2 ^ c) → Nat) (φ : OrdSentence c) :
    evalOrd (canonCol cnt) (stdLinOrd (sumAll cnt)).lt emptyEnv φ =
    evalOrd (canonCol (capCounts (efThresh φ.qrank) cnt))
      (stdLinOrd (sumAll (capCounts (efThresh φ.qrank) cnt))).lt emptyEnv φ := by
  apply evalOrd_eq_of_blockEF φ (Nat.le_refl φ.qrank)
  refine ⟨fun t => ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  unfold capCounts
  by_cases h : cnt t ≤ efThresh φ.qrank
  · exact Or.inl (Nat.min_eq_left h).symm
  · have hge : efThresh φ.qrank ≤ cnt t := by omega
    rw [Nat.min_eq_right hge]
    exact Or.inr ⟨hge, Nat.le_refl _⟩

/-! ## Section 6: Constructive Synthesis of the Order-Free Formula `elimOrder c φ` -/

def hasTypeAux (c : Nat) (t : Nat) {k : Nat} (i : Fin k) : (m : Nat) → m ≤ c → PureFormula c k
  | 0, _ => .top
  | m + 1, hm =>
    let lit : PureFormula c k :=
      if decodeBit t m then .color ⟨m, hm⟩ i else .neg (.color ⟨m, hm⟩ i)
    .conj (hasTypeAux c t i m (Nat.le_of_succ_le hm)) lit

theorem evalPure_hasTypeAux {c n k : Nat} (col : Fin n → Fin c → Bool)
    (t : Nat) (env : Fin k → Fin n) (i : Fin k) (m : Nat) (hm : m ≤ c) :
    evalPure col env (hasTypeAux c t i m hm) = true ↔
      ∀ p : Fin c, p.val < m → col (env i) p = decodeBit t p.val := by
  induction m with
  | zero =>
    simp [hasTypeAux, evalPure]
  | succ m ih =>
    simp only [hasTypeAux, evalPure, Bool.and_eq_true]
    rw [ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro ⟨hprev, hcur⟩ p hp
      by_cases hlt : p.val < m
      · exact hprev p hlt
      · have hpval : p.val = m := by omega
        have hpeq : p = ⟨m, hm⟩ := Fin.ext hpval
        subst hpeq
        cases hdb : decodeBit t m with
        | true => simp [hdb, evalPure] at hcur; exact hcur
        | false => simp [hdb, evalPure] at hcur; exact hcur
    · intro hall
      refine ⟨fun p hp => hall p (Nat.lt_succ_of_lt hp), ?_⟩
      have hm_eq := hall ⟨m, hm⟩ (Nat.lt_succ_self m)
      cases hdb : decodeBit t m with
      | true => simp [hdb, evalPure, hm_eq]
      | false => simp [hdb, evalPure, hm_eq]

def hasTypeFormula (c : Nat) (t : Fin (2 ^ c)) {k : Nat} (i : Fin k) : PureFormula c k :=
  hasTypeAux c t.val i c (Nat.le_refl c)

theorem evalPure_hasTypeFormula {c n k : Nat} (col : Fin n → Fin c → Bool)
    (t : Fin (2 ^ c)) (env : Fin k → Fin n) (i : Fin k) :
    evalPure col env (hasTypeFormula c t i) = true ↔ colorType col (env i) = t := by
  unfold hasTypeFormula
  rw [evalPure_hasTypeAux]
  constructor
  · intro hall
    apply Fin.ext
    simp only [colorType]
    have hfun : col (env i) = fun p : Fin c => decodeBit t.val p.val := by
      funext p; exact hall p p.isLt
    rw [hfun]
    exact encodeBits_decodeBit c t.val t.isLt
  · intro heq p _
    have hv : encodeBits c (col (env i)) = t.val := congrArg Fin.val heq
    rw [← hv]
    exact (decodeBit_encodeBits c (col (env i)) p).symm

theorem evalPure_neqList {c n m : Nat} (col : Fin n → Fin c → Bool)
    (env : Fin (m + 1) → Fin n) (l : List (Fin m)) (acc : PureFormula c (m + 1)) :
    evalPure col env (l.foldl (fun a j => .conj a (.neg (.eq ⟨0, by omega⟩ j.succ))) acc) = true ↔
      evalPure col env acc = true ∧ ∀ j ∈ l, env ⟨0, by omega⟩ ≠ env j.succ := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [evalPure, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hacc, hne⟩, hall⟩
      refine ⟨hacc, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hne
      · exact hall j hmem
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall a (List.mem_cons_self ..)⟩, fun j hj => hall j (List.mem_cons_of_mem a hj)⟩

def atLeastFrom (c : Nat) (t : Fin (2 ^ c)) : (k r : Nat) → PureFormula c k
  | _, 0 => .top
  | k, r + 1 =>
    let distinct := (List.finRange k).foldl
      (fun a j => .conj a (.neg (.eq ⟨0, by omega⟩ j.succ))) .top
    .ex (.conj (hasTypeFormula c t ⟨0, by omega⟩) (.conj distinct (atLeastFrom c t (k + 1) r)))

def atLeastSentence (c : Nat) (t : Fin (2 ^ c)) (r : Nat) : PureSentence c :=
  atLeastFrom c t 0 r

def unusedOfType {c n k : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c))
    (env : Fin k → Fin n) : Nat :=
  ((List.finRange n).filter (fun v =>
    decide (colorType col v = t) && !(List.finRange k).any (fun j => decide (env j = v)))).length

theorem filter_erase_one_len {α : Type} [DecidableEq α] (l : List α) (p q : α → Bool) {x : α}
    (hx : x ∈ l) (hnd : l.Nodup) (hpx : p x = true)
    (hq_eq : ∀ y, q y = (p y && !decide (y = x))) :
    (l.filter p).length = (l.filter q).length + 1 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hnd
    simp only [List.filter_cons, hq_eq a]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hpx, decide_true, Bool.not_true, Bool.and_false]
      have hsame : as.filter q = as.filter p := by
        apply List.filter_congr
        intro y hy
        rw [hq_eq y]
        have hne : y ≠ x := fun h => hcons.1 (h ▸ hy)
        simp [hne]
      rw [hsame]
      rfl
    · have hne : a ≠ x := fun h => hcons.1 (h ▸ hmem)
      simp only [hne, decide_false, Bool.not_false, Bool.and_true]
      have hrec := ih hmem hcons.2
      cases hpa : p a <;> simp <;> omega

theorem unusedOfType_envCons {c n k : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c))
    (env : Fin k → Fin n) {x : Fin n} (hxt : colorType col x = t)
    (hfresh : ∀ j : Fin k, env j ≠ x) :
    unusedOfType col t env = unusedOfType col t (envCons x env) + 1 := by
  unfold unusedOfType
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  apply filter_erase_one_len (List.finRange n)
    (fun v => decide (colorType col v = t) && !(List.finRange k).any (fun j => decide (env j = v)))
    (fun v => decide (colorType col v = t) && !(List.finRange (k + 1)).any (fun j => decide (envCons x env j = v)))
    (List.mem_finRange x) hnd
  · simp only [hxt, decide_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
    intro j _
    simp [hfresh j]
  · intro y
    have hany : (List.finRange (k + 1)).any (fun j => decide (envCons x env j = y)) =
        (decide (y = x) || (List.finRange k).any (fun j => decide (env j = y))) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨j, _, hj⟩
        cases j using Fin.cases with
        | zero => exact Or.inl hj.symm
        | succ j' => exact Or.inr ⟨j', List.mem_finRange j', hj⟩
      · rintro (rfl | ⟨j', _, hj'⟩)
        · exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        · exact ⟨j'.succ, List.mem_finRange _, hj'⟩
    rw [hany]
    cases decide (colorType col y = t) <;> cases decide (y = x) <;>
      cases (List.finRange k).any (fun j => decide (env j = y)) <;> rfl

theorem evalPure_atLeastFrom {c n : Nat} (col : Fin n → Fin c → Bool) (t : Fin (2 ^ c)) :
    ∀ (r k : Nat) (env : Fin k → Fin n),
      evalPure col env (atLeastFrom c t k r) = true ↔ r ≤ unusedOfType col t env := by
  intro r
  induction r with
  | zero =>
    intro k env
    simp [atLeastFrom, evalPure]
  | succ r ih =>
    intro k env
    simp only [atLeastFrom, evalPure]
    rw [existsFin_eq_true]
    constructor
    · rintro ⟨x, hx⟩
      simp only [Bool.and_eq_true] at hx
      have hxt0 := (evalPure_hasTypeFormula col t (envCons x env) ⟨0, Nat.zero_lt_succ k⟩).mp hx.1
      have hxt : colorType col x = t := by simpa only [envCons_zero] using hxt0
      have hdist := (evalPure_neqList col (envCons x env) (List.finRange k) .top).mp hx.2.1
      have hfresh : ∀ j : Fin k, env j ≠ x := fun j heq =>
        hdist.2 j (List.mem_finRange j) heq.symm
      have hrec := (ih (k + 1) (envCons x env)).mp hx.2.2
      have hlen := unusedOfType_envCons col t env hxt hfresh
      omega
    · intro hle
      have hpos : 0 < unusedOfType col t env := by omega
      unfold unusedOfType at hpos
      have hne : ((List.finRange n).filter (fun v =>
          decide (colorType col v = t) && !(List.finRange k).any (fun j => decide (env j = v)))) ≠ [] := by
        intro h; rw [h] at hpos; simp at hpos
      cases hfl : (List.finRange n).filter (fun v =>
          decide (colorType col v = t) && !(List.finRange k).any (fun j => decide (env j = v))) with
      | nil => exact absurd hfl hne
      | cons x xs =>
        have hxmem : x ∈ (List.finRange n).filter (fun v =>
            decide (colorType col v = t) && !(List.finRange k).any (fun j => decide (env j = v))) := by
          rw [hfl]; exact List.mem_cons_self ..
        have hxf := (List.mem_filter.mp hxmem).2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hxf
        have hxt : colorType col x = t := hxf.1
        have hfresh : ∀ j : Fin k, env j ≠ x := by
          intro j heq
          have := hxf.2 j (List.mem_finRange j)
          simp [heq] at this
        refine ⟨x, ?_⟩
        simp only [Bool.and_eq_true]
        have hxt0 : colorType col (envCons x env ⟨0, Nat.zero_lt_succ k⟩) = t := by
          simpa only [envCons_zero] using hxt
        refine ⟨(evalPure_hasTypeFormula col t (envCons x env) ⟨0, Nat.zero_lt_succ k⟩).mpr hxt0, ?_, ?_⟩
        · exact (evalPure_neqList col (envCons x env) (List.finRange k) .top).mpr
            ⟨rfl, fun j _ heq => hfresh j heq.symm⟩
        · rw [ih]
          have hlen := unusedOfType_envCons col t env hxt hfresh
          omega

theorem evalPure_atLeastSentence {c n : Nat} (col : Fin n → Fin c → Bool)
    (t : Fin (2 ^ c)) (r : Nat) :
    evalPure col emptyEnv (atLeastSentence c t r) = true ↔ r ≤ colorCount col t := by
  unfold atLeastSentence
  rw [evalPure_atLeastFrom]
  have hEq : unusedOfType col t (emptyEnv (n := n)) = colorCount col t := by
    unfold unusedOfType colorCount
    simp [List.finRange]
  rw [hEq]

def exactOrAtLeast (c : Nat) (T : Nat) (t : Fin (2 ^ c)) (val : Nat) : PureSentence c :=
  if val < T then
    .conj (atLeastSentence c t val) (.neg (atLeastSentence c t (val + 1)))
  else
    atLeastSentence c t T

theorem evalPure_exactOrAtLeast {c n : Nat} (col : Fin n → Fin c → Bool)
    (T : Nat) (t : Fin (2 ^ c)) (val : Nat) (hval : val ≤ T) :
    evalPure col emptyEnv (exactOrAtLeast c T t val) = true ↔
      min (colorCount col t) T = val := by
  unfold exactOrAtLeast
  split
  · rename_i hlt
    simp only [evalPure, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    have h1 := evalPure_atLeastSentence col t val
    have h2 := evalPure_atLeastSentence col t (val + 1)
    constructor
    · rintro ⟨ha, hb⟩
      have hge : val ≤ colorCount col t := h1.mp ha
      have hnot : ¬ (val + 1 ≤ colorCount col t) := fun h => hb (h2.mpr h)
      have heq : colorCount col t = val := by omega
      rw [heq]
      exact Nat.min_eq_left hval
    · intro hmin
      have hle_c : colorCount col t ≤ T := by
        by_cases hc : colorCount col t ≤ T
        · exact hc
        · have hge : T ≤ colorCount col t := by omega
          rw [Nat.min_eq_right hge] at hmin
          omega
      rw [Nat.min_eq_left hle_c] at hmin
      refine ⟨h1.mpr (by omega), fun h => ?_⟩
      have := h2.mp h
      omega
  · rename_i hge
    have hveq : val = T := by omega
    subst hveq
    rw [evalPure_atLeastSentence]
    constructor
    · intro h; exact Nat.min_eq_right h
    · intro h
      by_cases hc : colorCount col t ≤ val
      · rw [Nat.min_eq_left hc] at h; omega
      · omega

def profileSentence (c : Nat) (T : Nat) (σ : Fin (2 ^ c) → Nat) : PureSentence c :=
  (List.finRange (2 ^ c)).foldl (fun acc t => .conj acc (exactOrAtLeast c T t (σ t))) .top

theorem evalPure_profileSentence_aux {c n : Nat} (col : Fin n → Fin c → Bool)
    (T : Nat) (σ : Fin (2 ^ c) → Nat) (hσ : ∀ t, σ t ≤ T)
    (l : List (Fin (2 ^ c))) (acc : PureSentence c) :
    evalPure col emptyEnv (l.foldl (fun a t => .conj a (exactOrAtLeast c T t (σ t))) acc) = true ↔
      evalPure col emptyEnv acc = true ∧ ∀ t ∈ l, min (colorCount col t) T = σ t := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [evalPure, Bool.and_eq_true]
    rw [evalPure_exactOrAtLeast col T a (σ a) (hσ a)]
    constructor
    · rintro ⟨⟨hacc, ha⟩, hall⟩
      refine ⟨hacc, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ha
      · exact hall t hmem
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall a (List.mem_cons_self ..)⟩, fun t ht => hall t (List.mem_cons_of_mem a ht)⟩

theorem evalPure_profileSentence {c n : Nat} (col : Fin n → Fin c → Bool)
    (T : Nat) (σ : Fin (2 ^ c) → Nat) (hσ : ∀ t, σ t ≤ T) :
    evalPure col emptyEnv (profileSentence c T σ) = true ↔
      ∀ t : Fin (2 ^ c), min (colorCount col t) T = σ t := by
  unfold profileSentence
  rw [evalPure_profileSentence_aux col T σ hσ]
  simp [evalPure, List.mem_finRange]

def allTuples (T : Nat) : (m : Nat) → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range (T + 1)).flatMap (fun v => (allTuples T m).map (fun rest => v :: rest))

theorem mem_allTuples (T : Nat) : ∀ (m : Nat) (l : List Nat),
    l.length = m → (∀ v ∈ l, v ≤ T) → l ∈ allTuples T m := by
  intro m
  induction m with
  | zero =>
    intro l hl _
    cases l with
    | nil => exact List.mem_cons_self ..
    | cons _ _ => exact absurd hl (Nat.succ_ne_zero _)
  | succ m ih =>
    intro l hl hbd
    cases l with
    | nil => exact absurd hl (Nat.zero_ne_add_one m)
    | cons a as =>
      have ha : a < T + 1 := Nat.lt_succ_of_le (hbd a (List.mem_cons_self ..))
      have has := ih as (Nat.succ.inj hl) (fun v hv => hbd v (List.mem_cons_of_mem a hv))
      exact List.mem_flatMap.mpr
        ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨as, has, rfl⟩⟩

theorem allTuples_bound (T : Nat) : ∀ (m : Nat) (l : List Nat),
    l ∈ allTuples T m → l.length = m ∧ ∀ v ∈ l, v ≤ T := by
  intro m
  induction m with
  | zero =>
    intro l hl
    simp only [allTuples, List.mem_singleton] at hl
    subst hl
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ m ih =>
    intro l hl
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    rcases hl with ⟨a, ha, as, has, rfl⟩
    rcases ih as has with ⟨hlen, hbd⟩
    refine ⟨by simp [hlen], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · omega
    · exact hbd v hmem

def listToProfile (K : Nat) (l : List Nat) : Fin K → Nat :=
  fun t => (l[t.val]?).getD 0

theorem listToProfile_le {K T : Nat} {l : List Nat} (hl : l ∈ allTuples T K) (t : Fin K) :
    listToProfile K l t ≤ T := by
  rcases allTuples_bound T K l hl with ⟨hlen, hbd⟩
  unfold listToProfile
  have hlt : t.val < l.length := by rw [hlen]; exact t.isLt
  rw [List.getElem?_eq_getElem hlt]
  exact hbd _ (List.getElem_mem hlt)

/-- Constructive synthesis of the order-free `GraphLanguage c` sentence `elimOrder c φ`!
    Enumerates all capped color profiles `σ ∈ {0, ..., T(q)}^(2^c)` accepted by `φ` on their
    canonical block model, and disjoins their order-free profile sentences. -/
def elimOrder (c : Nat) (φ : OrdSentence c) : PureSentence c :=
  let T := efThresh φ.qrank
  (allTuples T (2 ^ c)).foldl (fun acc l =>
    let σ := listToProfile (2 ^ c) l
    if evalOrd (canonCol σ) (stdLinOrd (sumAll σ)).lt emptyEnv φ then
      .disj acc (profileSentence c T σ)
    else acc) .bot

theorem evalPure_elimOrder_aux {c n : Nat} (col : Fin n → Fin c → Bool) (φ : OrdSentence c)
    (l : List (List Nat)) (hl_ok : ∀ r ∈ l, r ∈ allTuples (efThresh φ.qrank) (2 ^ c))
    (acc : PureSentence c) :
    evalPure col emptyEnv (l.foldl (fun a r =>
      let σ := listToProfile (2 ^ c) r
      if evalOrd (canonCol σ) (stdLinOrd (sumAll σ)).lt emptyEnv φ then
        .disj a (profileSentence c (efThresh φ.qrank) σ)
      else a) acc) = true ↔
      evalPure col emptyEnv acc = true ∨
        ∃ r ∈ l,
          evalOrd (canonCol (listToProfile (2 ^ c) r))
            (stdLinOrd (sumAll (listToProfile (2 ^ c) r))).lt emptyEnv φ = true ∧
          ∀ t : Fin (2 ^ c), min (colorCount col t) (efThresh φ.qrank) = listToProfile (2 ^ c) r t := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    have ha_ok := hl_ok a (List.mem_cons_self ..)
    have has_ok : ∀ r ∈ as, r ∈ allTuples (efThresh φ.qrank) (2 ^ c) :=
      fun r hr => hl_ok r (List.mem_cons_of_mem a hr)
    rw [ih has_ok]
    cases hev : evalOrd (canonCol (listToProfile (2 ^ c) a))
        (stdLinOrd (sumAll (listToProfile (2 ^ c) a))).lt emptyEnv φ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨r, hr, h1, h2⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r, List.mem_cons_of_mem a hr, h1, h2⟩
      · rintro (hacc | ⟨r, hr, h1, h2⟩)
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hr with rfl | hmem
          · rw [hev] at h1; exact absurd h1 (by decide)
          · exact Or.inr ⟨r, hmem, h1, h2⟩
    | true =>
      simp only [↓reduceIte, evalPure, Bool.or_eq_true]
      rw [evalPure_profileSentence col (efThresh φ.qrank) (listToProfile (2 ^ c) a)
            (listToProfile_le ha_ok)]
      constructor
      · rintro ((hacc | hprof) | ⟨r, hr, h1, h2⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨a, List.mem_cons_self .., hev, hprof⟩
        · exact Or.inr ⟨r, List.mem_cons_of_mem a hr, h1, h2⟩
      · rintro (hacc | ⟨r, hr, h1, h2⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hr with rfl | hmem
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨r, hmem, h1, h2⟩

/-- **FLAGSHIP THEOREM 1.3 (Constructive Order-Invariant First-Order Collapse at Treewidth 0):**
    For EVERY color count `c : Nat` and EVERY order-invariant `OrderedGraphLanguage c` sentence
    `φ`, the explicitly constructed order-free `GraphLanguage c` sentence `elimOrder c φ` agrees
    with `φ` on ALL finite `c`-colored edgeless graphs (`n : Nat`, `col : Fin n → Fin c → Bool`)
    and ALL strict linear orders `ord : FinLinOrd n`!
    This directly refutes LTS's false `k = 0` disproof of `opg-order-invariant-queries` by
    proving the exact opposite (affirmative constructive theorem) on the repaired semantics. -/
theorem order_invariant_fo_collapse_tw0 (c : Nat) (φ : OrdSentence c)
    (hinv : IsOrderInvariant φ) :
    ∀ (n : Nat) (col : Fin n → Fin c → Bool) (ord : FinLinOrd n),
      evalOrd col ord.lt emptyEnv φ = evalPure col emptyEnv (elimOrder c φ) := by
  intro n col ord
  rw [evalOrd_eq_canonModel col ord φ hinv]
  rw [evalOrd_canon_eq_capped (colorCount col) φ]
  apply Bool.eq_iff_iff.mpr
  unfold elimOrder
  rw [evalPure_elimOrder_aux col φ (allTuples (efThresh φ.qrank) (2 ^ c)) (fun _ h => h) .bot]
  simp only [evalPure, Bool.false_eq_true, false_or]
  let cap := capCounts (efThresh φ.qrank) (colorCount col)
  let r₀ : List Nat := (List.finRange (2 ^ c)).map cap
  have hr₀_len : r₀.length = 2 ^ c := by simp [r₀]
  have hr₀_bd : ∀ v ∈ r₀, v ≤ efThresh φ.qrank := by
    intro v hv
    simp only [r₀, List.mem_map] at hv
    rcases hv with ⟨t, _, rfl⟩
    exact Nat.min_le_right _ _
  have hr₀_mem : r₀ ∈ allTuples (efThresh φ.qrank) (2 ^ c) :=
    mem_allTuples (efThresh φ.qrank) (2 ^ c) r₀ hr₀_len hr₀_bd
  have hr₀_eq : listToProfile (2 ^ c) r₀ = cap := by
    funext t
    unfold listToProfile
    have hlt : t.val < r₀.length := by rw [hr₀_len]; exact t.isLt
    rw [List.getElem?_eq_getElem hlt]
    simp [r₀]
  constructor
  · intro hev
    refine ⟨r₀, hr₀_mem, ?_, ?_⟩
    · rw [hr₀_eq]; exact hev
    · intro t; rw [hr₀_eq]; rfl
  · rintro ⟨r, _, h1, h2⟩
    have hprof : listToProfile (2 ^ c) r = capCounts (efThresh φ.qrank) (colorCount col) := by
      funext t; exact (h2 t).symm
    rw [hprof] at h1
    exact h1

end LTSFormalErrata.OrderInvariantRepair
