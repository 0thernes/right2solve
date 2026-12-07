module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Link 1: Ghost-Filter Soundness & `tools/check.sh` `autoImplicit` Audit

Formalizes the exact checker-soundness defect reported in `lefttosolve2/open-math-agents`
Issue `#224878` (`tools/check.sh:61` global `autoImplicit = true` / `relaxedAutoImplicit = true`)
and its live exploit on `erdos-689` (PR `#215840`), proving:

1. Over unrestricted filters (`SimpleFilter`), universal quantification over an unbound
   ghost filter `{atTop}` makes `∀ F, Frequently P F` unconditionally FALSE for every
   predicate `P` (witnessed by `botFilter`).
2. Even restricted to proper (`NeBot`) filters (`ProperFilter`), universal ghost-filter
   quantification collapses to pointwise universality:
   `(∀ F : ProperFilter Nat, Frequently P F) ↔ (∀ n : Nat, P n)`.
3. Hence any single finite failure `¬ P 1` immediately refutes the ghost-bound theorem
   via `pureProperFilter 1` (reproducing PR `#215840`'s `@h (pure 1)`), even when the
   intended asymptotic tail property `Frequently P atTopFilter` holds!
4. Models `tools/check.sh`'s Lean flags and proves that setting
   `autoImplicit = false ∧ relaxedAutoImplicit = false` eliminates all unbound-identifier
   ghost binders.

Zero Mathlib, zero `Classical.choice`, zero `sorry`.
-/

@[expose] public section

namespace AutoImplicitCovering.GhostFilterSoundness

/-- Constructive filter on `α` (upward-closed, closed under finite intersections, containing `univ`). -/
structure SimpleFilter (α : Type) where
  sets : (α → Prop) → Prop
  univ_mem : sets (fun _ => True)
  upward : ∀ {S T : α → Prop}, sets S → (∀ x, S x → T x) → sets T
  inter_mem : ∀ {S T : α → Prop}, sets S → sets T → sets (fun x => S x ∧ T x)

/-- Proper (`NeBot`) filter: every set in the filter is constructively inhabited. -/
structure ProperFilter (α : Type) extends SimpleFilter α where
  neBot : ∀ {S : α → Prop}, sets S → ∃ x, S x

/-- The degenerate bottom filter containing every predicate (including `fun _ => False`). -/
def botFilter (α : Type) : SimpleFilter α where
  sets := fun _ => True
  univ_mem := trivial
  upward := fun _ _ => trivial
  inter_mem := fun _ _ => trivial

/-- Principal filter `pure a` on `α`: sets containing `a`. -/
def pureProperFilter {α : Type} (a : α) : ProperFilter α where
  sets := fun S => S a
  univ_mem := trivial
  upward := fun hS hST => hST a hS
  inter_mem := fun hS hT => ⟨hS, hT⟩
  neBot := fun hS => ⟨a, hS⟩

/-- The intended asymptotic cofinite filter `atTop` on `Nat`. -/
def atTopFilter : ProperFilter Nat where
  sets := fun S => ∃ N : Nat, ∀ n : Nat, N ≤ n → S n
  univ_mem := ⟨0, fun _ _ => trivial⟩
  upward := fun ⟨N, hN⟩ hST => ⟨N, fun n hn => hST n (hN n hn)⟩
  inter_mem := fun ⟨N1, h1⟩ ⟨N2, h2⟩ =>
    ⟨Nat.max N1 N2, fun n hn =>
      ⟨h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn),
       h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)⟩⟩
  neBot := fun ⟨N, hN⟩ => ⟨N, hN N (Nat.le_refl N)⟩

/-- Constructive `Frequently P F`: `P` meets every set in `F`. -/
def Frequently {α : Type} (P : α → Prop) (F : SimpleFilter α) : Prop :=
  ∀ S : α → Prop, F.sets S → ∃ x : α, S x ∧ P x

/-- Characterization of `Frequently` along `pureProperFilter a`. -/
theorem frequently_pure_iff {α : Type} (P : α → Prop) (a : α) :
    Frequently P (pureProperFilter a).toSimpleFilter ↔ P a := by
  constructor
  · intro h
    obtain ⟨x, hx, hPx⟩ := h (fun y => y = a) rfl
    rw [hx] at hPx
    exact hPx
  · intro hPa S hSa
    exact ⟨a, hSa, hPa⟩

/-- Characterization of `Frequently` along `atTopFilter`: unboundedly often on `Nat`. -/
theorem frequently_atTop_iff (P : Nat → Prop) :
    Frequently P atTopFilter.toSimpleFilter ↔ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ P n := by
  constructor
  · intro h N
    exact h (fun n => N ≤ n) ⟨N, fun _ hn => hn⟩
  · intro h S ⟨N, hN⟩
    obtain ⟨n, hn, hPn⟩ := h N
    exact ⟨n, hN n hn, hPn⟩

/-- Theorem 1.1: Over unrestricted `SimpleFilter`, universal ghost-filter quantification is
    vacuously FALSE for EVERY predicate `P` (even `fun _ => True`), via `botFilter`. -/
theorem unrestricted_ghost_filter_always_false (P : Nat → Prop) :
    ¬ (∀ F : SimpleFilter Nat, Frequently P F) := by
  intro h
  obtain ⟨_, hFalse, _⟩ := h (botFilter Nat) (fun _ => False) trivial
  exact hFalse

/-- Theorem 1.2: Even restricted to `ProperFilter` (`NeBot`), quantifying over an unbound
    ghost filter `{atTop}` collapses identically to pointwise universality `∀ n, P n`. -/
theorem proper_ghost_filter_collapses_to_universal (P : Nat → Prop) :
    (∀ F : ProperFilter Nat, Frequently P F.toSimpleFilter) ↔ (∀ n : Nat, P n) := by
  constructor
  · intro h n
    exact (frequently_pure_iff P n).mp (h (pureProperFilter n))
  · intro hAll F S hS
    obtain ⟨x, hx⟩ := F.neBot hS
    exact ⟨x, hx, hAll x⟩

/-- Theorem 1.3: Any single finite counterexample `¬ P k` (e.g., `k = 1` in `erdos-689` PR #215840)
    refutes the ghost-bound theorem immediately via `pureProperFilter k`. -/
theorem ghost_filter_refuted_by_single_point (P : Nat → Prop) (k : Nat) (hk : ¬ P k) :
    ¬ (∀ F : ProperFilter Nat, Frequently P F.toSimpleFilter) := by
  intro h
  exact hk ((proper_ghost_filter_collapses_to_universal P).mp h k)

/-- Theorem 1.4 (Strict Semantic Separation): The intended asymptotic statement
    `Frequently (fun n => k ≤ n) atTopFilter` holds for every threshold `k`, whereas the
    ghost-bound statement fails whenever `1 ≤ k` (witnessed at `n = 0`). -/
theorem atTop_strictly_weaker_than_ghost_filter (k : Nat) (hk : 1 ≤ k) :
    Frequently (fun n => k ≤ n) atTopFilter.toSimpleFilter ∧
    ¬ (∀ F : ProperFilter Nat, Frequently (fun n => k ≤ n) F.toSimpleFilter) := by
  constructor
  · rw [frequently_atTop_iff]
    intro N
    exact ⟨Nat.max N k, Nat.le_max_left N k, Nat.le_max_right N k⟩
  · apply ghost_filter_refuted_by_single_point (fun n => k ≤ n) 0
    omega

/-- Configuration model of `tools/check.sh` Lean elaborator options for `OMAStatements`. -/
structure CheckShConfig where
  autoImplicit : Bool
  relaxedAutoImplicit : Bool
  deriving DecidableEq, Repr

/-- Live LTS `tools/check.sh:61` configuration (commits up through `551425b8`, Dec 7, 2026). -/
def ltsCheckShConfig : CheckShConfig :=
  { autoImplicit := true, relaxedAutoImplicit := true }

/-- Repaired `tools/check.sh` configuration disabling all implicit ghost binders. -/
def repairedCheckShConfig : CheckShConfig :=
  { autoImplicit := false, relaxedAutoImplicit := false }

/-- Whether a Lean elaborator under `cfg` silently accepts a statement containing an
    unbound identifier (such as `atTop` without `open Filter`) as a ghost `∀`-binder. -/
def admitsGhostBinder (cfg : CheckShConfig) (hasUnboundIdent : Bool) : Bool :=
  hasUnboundIdent && (cfg.autoImplicit || cfg.relaxedAutoImplicit)

/-- Whether a checker configuration guarantees zero silent ghost binders for every statement. -/
def isGhostBinderSafe (cfg : CheckShConfig) : Prop :=
  ∀ hasUnboundIdent : Bool, admitsGhostBinder cfg hasUnboundIdent = false

/-- Theorem 1.5: Live `tools/check.sh` admits ghost binders on any statement with an unbound
    identifier (witnessing `erdos-689` PR #215840), while the repaired config is universally safe. -/
theorem lts_check_sh_ghost_vulnerability_and_repair :
    admitsGhostBinder ltsCheckShConfig true = true ∧
    isGhostBinderSafe repairedCheckShConfig ∧
    (∀ cfg : CheckShConfig, isGhostBinderSafe cfg ↔
      (cfg.autoImplicit = false ∧ cfg.relaxedAutoImplicit = false)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b
    cases b <;> rfl
  · intro cfg
    cases cfg with
    | mk a r =>
      cases a <;> cases r <;>
        constructor <;> intro h
      · exact ⟨rfl, rfl⟩
      · intro b; cases b <;> rfl
      · have h1 := h true; simp [admitsGhostBinder] at h1
      · exact absurd h.2 (by decide)
      · have h1 := h true; simp [admitsGhostBinder] at h1
      · exact absurd h.1 (by decide)
      · have h1 := h true; simp [admitsGhostBinder] at h1
      · exact absurd h.1 (by decide)

end AutoImplicitCovering.GhostFilterSoundness
