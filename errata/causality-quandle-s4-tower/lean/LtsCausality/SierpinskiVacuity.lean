/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
module

namespace LtsCausality.SierpinskiVacuity

/-! # Constructive Vacuity Refutation of LTS `mo-263955` (`marcusbuffett`, 62 pts, `pending`)

In LTS `proofs/mo-263955.lean`, the statement hypothesizes a topological space `X` together with a
topology `t` on `Opens X` satisfying BOTH:
1. `@T2Space (Opens X) t` (Hausdorff — hence `T1`), AND
2. `sierpinskiExponential t` (making `Opens X` the exponential object `S^X` of the Sierpiński space `S`).

This module proves constructively (zero Mathlib, zero `Classical.choice`, zero `LEM`):
1. Any continuous map `c : Sierpinski → Z` into a `T1` space satisfies `c false ≠ c true → False`.
2. For any `TopSpace X` and any `τOpens : TopSpace (Opens X)` satisfying the Sierpiński exponential
   universal property, the canonical curry map `c : Bool → Opens X` sending `false ↦ ∅` and
   `true ↦ X` is continuous.
3. Consequently, if `τOpens` is `T1` (and a fortiori if `τOpens` is `T2` / Hausdorff, as assumed
   in LTS `mo-263955`), then **`X → False` (`IsEmpty X`)**!
4. Therefore the continuous function space `C(X, Y)` is a subsingleton (all maps `X → Y` are
   vacuously equal), so the entire claimed theorem in `mo-263955` collapses to the empty space!
5. **Positive Repair Witness:** On `X = Unit`, the genuine Sierpiński exponential topology on
   `Opens Unit` IS `T0` and explicitly NOT `T1` (and NOT `T2`), proving that weakening `T2` to `T0`
   removes the vacuity.
-/

/-! ## 1. Constructive Zero-Mathlib Topology Core -/

/-- Constructive topological space structure on `X`. -/
public structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V : X → Prop, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (X → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- Product topology on `X × Y` (open sets are arbitrary unions of open rectangles). -/
@[expose] public def prodTop {X Y : Type} (τX : TopSpace X) (τY : TopSpace Y) : TopSpace (X × Y) where
  IsOpen W := ∀ p : X × Y, W p →
    ∃ (U : X → Prop) (V : Y → Prop), τX.IsOpen U ∧ τY.IsOpen V ∧ U p.1 ∧ V p.2 ∧
      ∀ q : X × Y, U q.1 → V q.2 → W q
  isOpen_empty := fun _ hp => False.elim hp
  isOpen_univ := fun _ _ =>
    ⟨fun _ => True, fun _ => True, τX.isOpen_univ, τY.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := by
    intro W1 W2 h1 h2 p ⟨hp1, hp2⟩
    rcases h1 p hp1 with ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩
    rcases h2 p hp2 with ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      τX.isOpen_inter U1 U2 hU1 hU2, τY.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun q ⟨hqU1, hqU2⟩ ⟨hqV1, hqV2⟩ => ⟨hsub1 q hqU1 hqV1, hsub2 q hqU2 hqV2⟩⟩
  isOpen_sUnion := by
    intro F hF p ⟨W, hWF, hpW⟩
    rcases hF W hWF p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hWF, hsub q hqU hqV⟩⟩

/-- Continuity between two topological spaces. -/
@[expose] public def Continuous {X Y : Type} (τX : TopSpace X) (τY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ V : Y → Prop, τY.IsOpen V → τX.IsOpen (fun x => V (f x))

/-- Separation axioms `T0`, `T1`, `T2` (Hausdorff). -/
@[expose] public def IsT0 {X : Type} (τ : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : X → Prop, τ.IsOpen U ∧ ((U x ∧ ¬ U y) ∨ (U y ∧ ¬ U x))

@[expose] public def IsT1 {X : Type} (τ : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : X → Prop, τ.IsOpen U ∧ U x ∧ ¬ U y

@[expose] public def IsT2 {X : Type} (τ : TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ (U V : X → Prop), τ.IsOpen U ∧ τ.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

public theorem isT1_of_isT2 {X : Type} {τ : TopSpace X} (h : IsT2 τ) : IsT1 τ := by
  intro x y hxy
  rcases h x y hxy with ⟨U, V, hU, _, hUx, hVy, hdisj⟩
  exact ⟨U, hU, hUx, fun hUy => hdisj y ⟨hUy, hVy⟩⟩

/-! ## 2. The Sierpiński Space `S`, `Opens X`, and the Exponential Universal Property -/

/-- The Sierpiński topology on `Bool`: open sets are `∅`, `{true}`, and `{false, true}`
    (equivalently upward-closed predicates: `U false → U true`). -/
@[expose] public def sierpinskiTop : TopSpace Bool where
  IsOpen U := U false → U true
  isOpen_empty := fun h => h
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV ⟨h1, h2⟩ => ⟨hU h1, hV h2⟩
  isOpen_sUnion := fun _ hF ⟨U, hUF, hUf⟩ => ⟨U, hUF, hF U hUF hUf⟩

/-- Purely constructive lemma (zero `Classical.choice`):
    Any continuous map `c : Sierpinski → Z` into a `T1` space cannot distinguish `false` and `true`! -/
public theorem continuous_from_sierpinski_t1_not_ne {Z : Type} {τZ : TopSpace Z}
    (hT1 : IsT1 τZ) {c : Bool → Z} (hc : Continuous sierpinskiTop τZ c) :
    c false ≠ c true → False := by
  intro hne
  rcases hT1 (c false) (c true) hne with ⟨U, hUopen, hUf, hUt⟩
  have hpre : sierpinskiTop.IsOpen (fun b => U (c b)) := hc U hUopen
  exact hUt (hpre hUf)

/-- Open subsets of `(X, τX)`. -/
public structure Opens {X : Type} (τX : TopSpace X) where
  carrier : X → Prop
  isOpen : τX.IsOpen carrier

@[expose] public def Opens.bot {X : Type} (τX : TopSpace X) : Opens τX :=
  ⟨fun _ => False, τX.isOpen_empty⟩

@[expose] public def Opens.top {X : Type} (τX : TopSpace X) : Opens τX :=
  ⟨fun _ => True, τX.isOpen_univ⟩

/-- The Sierpiński exponential universal property for a topology `τO` on `Opens τX`:
    for every test space `(Y, τY)` and map `g : Y → Opens τX`, `g` is continuous iff the
    uncurried open-set membership predicate `{(y, x) | x ∈ g y}` is open in `Y × X`!
    (Equivalently, `Opens τX ≅ S^X` as an exponential object in `Top`.) -/
@[expose] public def IsSierpinskiExponential {X : Type} {τX : TopSpace X}
    (τO : TopSpace (Opens τX)) : Prop :=
  ∀ (Y : Type) (τY : TopSpace Y) (g : Y → Opens τX),
    Continuous τY τO g ↔ (prodTop τY τX).IsOpen (fun p : Y × X => (g p.1).carrier p.2)

/-! ## 3. Exact Vacuity Collapse Theorems (`mo-263955`) -/

/-- Canonical test map `c : Sierpinski → Opens τX` sending `false ↦ ∅` and `true ↦ X`. -/
@[expose] public def botTopMap {X : Type} (τX : TopSpace X) : Bool → Opens τX
  | false => Opens.bot τX
  | true  => Opens.top τX

/-- For ANY topological space `(X, τX)` and ANY Sierpiński exponential topology `τO` on `Opens τX`,
    the map `botTopMap : Sierpinski → Opens τX` (`false ↦ ∅`, `true ↦ X`) is ALWAYS continuous! -/
public theorem botTopMap_continuous {X : Type} {τX : TopSpace X} {τO : TopSpace (Opens τX)}
    (hexp : IsSierpinskiExponential τO) :
    Continuous sierpinskiTop τO (botTopMap τX) := by
  rw [hexp Bool sierpinskiTop (botTopMap τX)]
  intro p hp
  rcases p with ⟨b, x⟩
  cases b with
  | false => exact False.elim hp
  | true =>
    refine ⟨fun b => b = true, fun _ => True, ?_, τX.isOpen_univ, rfl, trivial, ?_⟩
    · intro hf; exact absurd hf (by decide)
    · intro q hq _; rcases q with ⟨qb, qx⟩; simp only at hq; subst hq; exact trivial

/-- **Theorem 1 (Sierpiński Exponential + `T1` Forces `IsEmpty X`):**
    If `Opens τX` admits a `T1` topology satisfying `IsSierpinskiExponential`, then `X` MUST BE EMPTY
    (`X → False`)! Constructive proof with ZERO `Classical.choice`! -/
public theorem sierpinski_exponential_t1_forces_empty {X : Type} {τX : TopSpace X}
    {τO : TopSpace (Opens τX)}
    (hT1 : IsT1 τO) (hexp : IsSierpinskiExponential τO) : X → False := by
  intro x
  have hne : botTopMap τX false ≠ botTopMap τX true := by
    intro heq
    have hc := congrArg (fun u => u.carrier x) heq
    have htrue : (botTopMap τX true).carrier x := trivial
    rw [← hc] at htrue
    exact htrue
  exact continuous_from_sierpinski_t1_not_ne hT1 (botTopMap_continuous hexp) hne

/-- **Theorem 2 (Exact LTS `mo-263955` Vacuity Collapse — `T2` + `IsSierpinskiExponential`):**
    Under the EXACT hypotheses of LTS `proofs/mo-263955.lean` (`@T2Space _ t` AND
    `sierpinskiExponential t`), `X` is forced to be EMPTY (`X → False`), and EVERY two maps
    `f g : X → Y` (in particular every two continuous functions in `C(X, Y)`) are vacuously equal! -/
public theorem mo_263955_vacuity_collapse {X Y : Type} {τX : TopSpace X}
    {τO : TopSpace (Opens τX)}
    (hT2 : IsT2 τO) (hexp : IsSierpinskiExponential τO) :
    (X → False) ∧ (∀ f g : X → Y, f = g) := by
  have hempty : X → False := sierpinski_exponential_t1_forces_empty (isT1_of_isT2 hT2) hexp
  exact ⟨hempty, fun f g => funext fun x => False.elim (hempty x)⟩

/-! ## 4. Positive Repair Witness: `Sierpinski ≅ S^Unit` is a `T0` (Non-`T1`, Non-`T2`) Exponential -/

/-- Discrete topology on `Unit`. -/
@[expose] public def unitTop : TopSpace Unit where
  IsOpen _ := True
  isOpen_empty := trivial
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- **Theorem 3 (Positive Repair Witness — `sierpinskiTop` is `T0`, NOT `T1`, NOT `T2`,
    and satisfies the exact Sierpiński exponential universal property over the non-empty space `Unit`!):**
    This proves that weakening `@T2Space` to `T0Space` in `mo-263955` restores non-vacuity! -/
public theorem sierpinski_is_T0 : IsT0 sierpinskiTop := by
  intro x y hxy
  cases x <;> cases y
  · exact absurd rfl hxy
  · refine ⟨fun b => b = true, ?_, Or.inr ⟨rfl, by decide⟩⟩
    intro hf; exact absurd hf (by decide)
  · refine ⟨fun b => b = true, ?_, Or.inl ⟨rfl, by decide⟩⟩
    intro hf; exact absurd hf (by decide)
  · exact absurd rfl hxy

public theorem sierpinski_not_T1 : ¬ IsT1 sierpinskiTop := by
  intro hT1
  exact continuous_from_sierpinski_t1_not_ne hT1 (fun _ hV => hV) (by decide)

public theorem sierpinski_not_T2 : ¬ IsT2 sierpinskiTop :=
  fun hT2 => sierpinski_not_T1 (isT1_of_isT2 hT2)

public theorem sierpinski_is_exponential_over_unit :
    ∀ (Y : Type) (τY : TopSpace Y) (g : Y → Bool),
      Continuous τY sierpinskiTop g ↔ (prodTop τY unitTop).IsOpen (fun p : Y × Unit => g p.1 = true) := by
  intro Y τY g
  constructor
  · intro hcont p hp
    have hT : sierpinskiTop.IsOpen (fun b => b = true) := fun hf => absurd hf (by decide)
    have hU : τY.IsOpen (fun y => g y = true) := hcont _ hT
    exact ⟨fun y => g y = true, fun _ => True, hU, trivial, hp, trivial, fun _ hq _ => hq⟩
  · intro hopen V hVopen
    -- Constructively, {y | V (g y)} is the union of open sets:
    --   - `fun _ => True` whenever `V false` (since `hVopen` then gives `V true` too!)
    --   - `fun y => g y = true` whenever `V true`
    have hgopen : τY.IsOpen (fun y => g y = true) := by
      have hU : τY.IsOpen (fun y => ∃ U : Y → Prop,
          (τY.IsOpen U ∧ ∀ y', U y' → g y' = true) ∧ U y) :=
        τY.isOpen_sUnion _ (fun _ h => h.1)
      have heq : (fun y => g y = true) =
          (fun y => ∃ U : Y → Prop, (τY.IsOpen U ∧ ∀ y', U y' → g y' = true) ∧ U y) := by
        funext y; apply propext; constructor
        · intro hy
          rcases hopen (y, ()) hy with ⟨U, _, hUo, _, hyU, hV0, hsub⟩
          exact ⟨U, ⟨hUo, fun y' hy' => hsub (y', ()) hy' hV0⟩, hyU⟩
        · rintro ⟨U, ⟨_, hsub⟩, hyU⟩; exact hsub y hyU
      rw [heq]; exact hU
    let F : (Y → Prop) → Prop := fun A =>
      (V false ∧ A = fun _ => True) ∨ (V true ∧ A = fun y => g y = true)
    have hFopen : ∀ A, F A → τY.IsOpen A := by
      rintro A (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact τY.isOpen_univ
      · exact hgopen
    have heq : (fun y => V (g y)) = (fun y => ∃ A, F A ∧ A y) := by
      funext y; apply propext; constructor
      · intro hVy
        cases hgy : g y with
        | false =>
          rw [hgy] at hVy
          exact ⟨fun _ => True, Or.inl ⟨hVy, rfl⟩, trivial⟩
        | true =>
          rw [hgy] at hVy
          exact ⟨fun y' => g y' = true, Or.inr ⟨hVy, rfl⟩, hgy⟩
      · rintro ⟨A, (⟨hVf, rfl⟩ | ⟨hVt, rfl⟩), hAy⟩
        · cases g y with
          | false => exact hVf
          | true => exact hVopen hVf
        · rw [hAy]; exact hVt
    rw [heq]
    exact τY.isOpen_sUnion F hFopen

end LtsCausality.SierpinskiVacuity
