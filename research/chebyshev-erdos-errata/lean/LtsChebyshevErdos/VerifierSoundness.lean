module

/-!
# Machine-Checked Formal Soundness & Verifier-Bypass Metatheory for Left to Solve (LTS)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

@[expose] public section

namespace LtsChebyshevErdos.VerifierSoundness

/-! ## 1. Modus-Ponens Dummy-Theorem Escape (`Erdos101.R44..R64`, 758 files) -/

structure TwoHypReduction (P : Prop) where
  H1 : Prop
  H2 : Prop
  glue : H1 → H2 → P

def dummyTheoremReduction (P T : Prop) : TwoHypReduction P where
  H1 := T
  H2 := T → P
  glue := fun h1 h2 => h2 h1

theorem dummy_reduction_discharges_H1_without_progress (P T : Prop) (hT : T) :
    (dummyTheoremReduction P T).H1 ∧ ((dummyTheoremReduction P T).H2 ↔ P) := by
  refine ⟨hT, ?_⟩
  constructor
  · intro h; exact h hT
  · intro hP _; exact hP

/-! ## 2. Modifier-Prefix Regex Bypass (`tools/lint.py:630` vs `643-645`, 1,320 files) -/

inductive DeclModifier where
  | none
  | noncomputableOnly
  | privateMod
  | protectedMod
  | localMod
  | scopedMod
  | partialMod
  | attributeMod
  deriving DecidableEq, Repr

inductive DeclKind where
  | defKw
  | abbrevKw
  | structureKw
  | inductiveKw
  | classKw
  | instanceKw
  | lemmaKw
  | theoremKw
  deriving DecidableEq, Repr

structure TopDecl where
  modifier : DeclModifier
  kind : DeclKind
  name : String
  deriving DecidableEq, Repr

def isForbiddenHelperKind : DeclKind → Bool
  | .defKw | .abbrevKw | .structureKw | .inductiveKw | .classKw | .instanceKw => true
  | .lemmaKw | .theoremKw => false

def isHypothesisName (s : String) : Bool :=
  s == "H1" || s == "H2" || s == "H3" || s == "H4"

def unpatchedLintRejects (d : TopDecl) : Bool :=
  match d.modifier with
  | .none | .noncomputableOnly =>
    isForbiddenHelperKind d.kind && !isHypothesisName d.name
  | _ => false

def patchedLintRejects (d : TopDecl) : Bool :=
  isForbiddenHelperKind d.kind && !isHypothesisName d.name

theorem unpatched_lint_bypassed_by_private_def :
    ∃ d : TopDecl,
      isForbiddenHelperKind d.kind = true ∧
      isHypothesisName d.name = false ∧
      unpatchedLintRejects d = false ∧
      patchedLintRejects d = true := by
  refine ⟨⟨.privateMod, .defKw, "eChar"⟩, rfl, rfl, rfl, rfl⟩

theorem patched_lint_sound_and_complete (d : TopDecl) :
    patchedLintRejects d = true ↔
      (isForbiddenHelperKind d.kind = true ∧ isHypothesisName d.name = false) := by
  unfold patchedLintRejects
  cases h1 : isForbiddenHelperKind d.kind <;> cases h2 : isHypothesisName d.name <;> decide

/-! ## 3. Disproof-Gating Unsoundness (`tools/lint.py:459`) -/

inductive NodeStatus where
  | openNode
  | provedNode
  | disprovedNode
  deriving DecidableEq, Repr

structure BranchRecord where
  holds : Bool
  disproofSubmitted : Bool
  disproofsEnabled : Bool
  deriving DecidableEq

def effectiveStatus (b : BranchRecord) : NodeStatus :=
  if b.disproofSubmitted && b.disproofsEnabled then .disprovedNode else .openNode

theorem disproof_gating_keeps_false_branch_live :
    ∃ b : BranchRecord,
      b.holds = false ∧
      b.disproofSubmitted = true ∧
      b.disproofsEnabled = false ∧
      effectiveStatus b = .openNode :=
  ⟨⟨false, true, false⟩, rfl, rfl, rfl, rfl⟩

theorem enabling_disproofs_prunes_refuted_branch (b : BranchRecord)
    (hsub : b.disproofSubmitted = true) (hen : b.disproofsEnabled = true) :
    effectiveStatus b = .disprovedNode := by
  simp [effectiveStatus, hsub, hen]

/-! ## 4. Frontier `openNeeded = 0` Soundness Theorem (`wiki.lefttosolve.com/api/frontier`) -/

inductive ReductionTree where
  | leaf (proved : Bool)
  | andNode (children : List ReductionTree)
  | orNode (alts : List ReductionTree)

mutual
  def isClosed : ReductionTree → Bool
    | .leaf b => b
    | .andNode cs => allClosed cs
    | .orNode alts => anyClosed alts

  def allClosed : List ReductionTree → Bool
    | [] => true
    | t :: ts => isClosed t && allClosed ts

  def anyClosed : List ReductionTree → Bool
    | [] => false
    | t :: ts => isClosed t || anyClosed ts
end

def optMin (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (if x ≤ y then x else y)

def optAdd (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

mutual
  def soundOpenNeeded : ReductionTree → Option Nat
    | .leaf true => some 0
    | .leaf false => some 1
    | .andNode cs => sumOpenNeeded cs
    | .orNode alts => minOpenNeeded alts

  def sumOpenNeeded : List ReductionTree → Option Nat
    | [] => some 0
    | t :: ts => optAdd (soundOpenNeeded t) (sumOpenNeeded ts)

  def minOpenNeeded : List ReductionTree → Option Nat
    | [] => none
    | t :: ts => optMin (soundOpenNeeded t) (minOpenNeeded ts)
end

def buggyAndOpenNeeded (children : List ReductionTree) : Nat :=
  match children with
  | [] => 0
  | c :: cs =>
    let v := match c with | .leaf true => 0 | _ => 1
    Nat.min v (match cs with | [] => v | _ => buggyAndOpenNeeded cs)

theorem frontier_buggy_openNeeded_zero_on_open_target :
    let t := ReductionTree.andNode [.leaf true, .leaf false]
    isClosed t = false ∧
    buggyAndOpenNeeded [.leaf true, .leaf false] = 0 ∧
    soundOpenNeeded t = some 1 := by
  decide

mutual
  theorem soundOpenNeeded_zero_iff_aux (t : ReductionTree) :
      soundOpenNeeded t = some 0 ↔ isClosed t = true :=
    match t with
    | .leaf true => by simp [soundOpenNeeded, isClosed]
    | .leaf false => by simp [soundOpenNeeded, isClosed]
    | .andNode cs => sumOpenNeeded_zero_iff_aux cs
    | .orNode alts => minOpenNeeded_zero_iff_aux alts

  theorem sumOpenNeeded_zero_iff_aux (cs : List ReductionTree) :
      sumOpenNeeded cs = some 0 ↔ allClosed cs = true :=
    match cs with
    | [] => by simp [sumOpenNeeded, allClosed]
    | t :: ts => by
      simp only [sumOpenNeeded, allClosed, Bool.and_eq_true]
      have iht := soundOpenNeeded_zero_iff_aux t
      have ihts := sumOpenNeeded_zero_iff_aux ts
      cases h1 : soundOpenNeeded t <;> cases h2 : sumOpenNeeded ts <;> simp [optAdd]
      · intro ht; exfalso; rw [h1] at iht; exact (by simp : (none : Option Nat) ≠ some 0) (iht.mpr ht)
      · intro ht; exfalso; rw [h1] at iht; exact (by simp : (none : Option Nat) ≠ some 0) (iht.mpr ht)
      · intro _
        cases hts : allClosed ts
        · rfl
        · exfalso; rw [h2] at ihts; exact (by simp : (none : Option Nat) ≠ some 0) (ihts.mpr hts)
      · rename_i a b
        constructor
        · rintro ⟨ha, hb⟩
          subst ha; subst hb
          exact ⟨iht.mp h1, ihts.mp h2⟩
        · rintro ⟨ht, hts⟩
          have ha : some a = some 0 := h1.symm.trans (iht.mpr ht)
          have hb : some b = some 0 := h2.symm.trans (ihts.mpr hts)
          cases ha; cases hb; exact ⟨rfl, rfl⟩

  theorem minOpenNeeded_zero_iff_aux (alts : List ReductionTree) :
      minOpenNeeded alts = some 0 ↔ anyClosed alts = true :=
    match alts with
    | [] => by simp [minOpenNeeded, anyClosed]
    | t :: ts => by
      simp only [minOpenNeeded, anyClosed, Bool.or_eq_true]
      have iht := soundOpenNeeded_zero_iff_aux t
      have ihts := minOpenNeeded_zero_iff_aux ts
      cases h1 : soundOpenNeeded t <;> cases h2 : minOpenNeeded ts <;> simp [optMin]
      · constructor
        · cases ht : isClosed t
          · rfl
          · exfalso; rw [h1] at iht; exact (by simp : (none : Option Nat) ≠ some 0) (iht.mpr ht)
        · cases hts : anyClosed ts
          · rfl
          · exfalso; rw [h2] at ihts; exact (by simp : (none : Option Nat) ≠ some 0) (ihts.mpr hts)
      · rename_i b
        constructor
        · intro hb; subst hb; exact Or.inr (ihts.mp h2)
        · rintro (ht | hts)
          · exfalso; rw [h1] at iht; exact (by simp : (none : Option Nat) ≠ some 0) (iht.mpr ht)
          · have hb : some b = some 0 := h2.symm.trans (ihts.mpr hts)
            cases hb; rfl
      · rename_i a
        constructor
        · intro ha; subst ha; exact Or.inl (iht.mp h1)
        · rintro (ht | hts)
          · have ha : some a = some 0 := h1.symm.trans (iht.mpr ht)
            cases ha; rfl
          · exfalso; rw [h2] at ihts; exact (by simp : (none : Option Nat) ≠ some 0) (ihts.mpr hts)
      · rename_i a b
        constructor
        · intro hmin
          split at hmin
          · cases hmin; exact Or.inl (iht.mp h1)
          · cases hmin; exact Or.inr (ihts.mp h2)
        · rintro (ht | hts)
          · have ha : some a = some 0 := h1.symm.trans (iht.mpr ht)
            cases ha; simp
          · have hb : some b = some 0 := h2.symm.trans (ihts.mpr hts)
            cases hb; split <;> omega
end

/-- **Soundness Theorem for `soundOpenNeeded`:**
    `soundOpenNeeded t = some 0` if and only if `isClosed t = true`. -/
theorem soundOpenNeeded_eq_zero_iff :
    (∀ t : ReductionTree, soundOpenNeeded t = some 0 ↔ isClosed t = true) ∧
    (∀ cs : List ReductionTree, sumOpenNeeded cs = some 0 ↔ allClosed cs = true) ∧
    (∀ alts : List ReductionTree, minOpenNeeded alts = some 0 ↔ anyClosed alts = true) :=
  ⟨soundOpenNeeded_zero_iff_aux, sumOpenNeeded_zero_iff_aux, minOpenNeeded_zero_iff_aux⟩

end LtsChebyshevErdos.VerifierSoundness
