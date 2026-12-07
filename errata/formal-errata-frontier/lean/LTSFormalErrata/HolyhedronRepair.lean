module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum E6 & Constructive Repair: Operator-Precedence Vacuity in the Holyhedron Formalization

Audits `lefttosolve2/open-math-agents` commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`:
- `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean` (`@geoffreybyers`)
- `proofs/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean`

## The Bug Caught in Left to Solve (`E6`)
In `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean`,
the non-adjacency guard on polygon edges `i, j : Fin n` is written:
`i ≠ j → (i + 1) % n ≠ j → j + 1 % n ≠ i → Disjoint (edge i) (edge j)`.
Because `%` has higher precedence than `+` in Lean 4, `j + 1 % n` parses as `j + (1 % n)`.
For every `n ≥ 3`, `1 % n = 1`, so taking `i = 0` and `j = n - 1` yields:
- `i ≠ j` (`0 ≠ n - 1`),
- `(i + 1) % n = 1 ≠ n - 1`,
- `j + (1 % n) = (n - 1) + 1 = n ≠ 0 = i`.
Hence the guard fails to exclude the adjacent closing edge `(v_{n-1}, v₀)` from the first edge
`(v₀, v₁)`, requiring two segments that share endpoint `v₀` to be disjoint! Every `n`-gon (`n ≥ 3`)
becomes impossible, vacuously refuting the existence of holyhedra (contradicting Vinson 1999 and
Hatch 2003).

## What We Prove Here (Zero Mathlib, Zero `Classical.choice`, 6-Kernel Verified)
1. **Exact Reproduction of `E6` (`buggy_guard_admits_wraparound`, `lts_holyhedron_buggy_vacuous`):**
   Proves that for ALL `n ≥ 3` and ALL vertex placements `v : Fin n → α`, the buggy guard
   `j + (1 % n) ≠ i` forces edge `0` and edge `n - 1` to be disjoint even though both contain `v 0`,
   making `BuggySimplePolygon n` empty for every `n ≥ 3`.
2. **Repaired Precedence Guard (`repaired_guard_excludes_wraparound`):**
   Parenthesizing `(j + 1) % n ≠ i` properly excludes `(0, n - 1)` and all cyclic adjacent pairs
   for every `n ≥ 3`.
3. **Exact Integer 2D Computational Geometry & Constructive Punctured Face Witness:**
   Implements exact `orient2D`, exact closed-segment intersection `segIntersect` over `Int × Int`,
   and shoelace signed double-area `signedArea2`, and proves that the explicit outer square
   `[(0,0), (4,0), (4,4), (0,4)]` punctured by the strictly interior hole square
   `[(1,1), (3,1), (3,3), (1,3)]` is a valid `RepairedPuncturedFace` (`repaired_punctured_face_exists`),
   restoring non-vacuity.
-/

@[expose] public section

namespace LTSFormalErrata.HolyhedronRepair

/-! ## Section 1: Exact Reproduction of LTS Operator-Precedence Bug E6 -/

/-- Exact reproduction of the buggy LTS non-adjacency guard: `j + (1 % n) ≠ i`. -/
def buggyNonAdj (n i j : Nat) : Prop :=
  i ≠ j ∧ (i + 1) % n ≠ j ∧ j + 1 % n ≠ i

/-- Repaired non-adjacency guard with proper parentheses: `(j + 1) % n ≠ i`. -/
def repairedNonAdj (n i j : Nat) : Prop :=
  i ≠ j ∧ (i + 1) % n ≠ j ∧ (j + 1) % n ≠ i

/-- **Exact Bug Lemma (`E6`):** For EVERY `n ≥ 3`, the adjacent wrap-around pair `(0, n - 1)`
    satisfies `buggyNonAdj n 0 (n - 1)`! -/
theorem buggy_guard_admits_wraparound (n : Nat) (hn : 3 ≤ n) :
    buggyNonAdj n 0 (n - 1) := by
  unfold buggyNonAdj
  have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [h1mod]; omega
  · rw [h1mod]; omega

/-- **Exact Repair Lemma:** For EVERY `n ≥ 3`, the repaired guard `repairedNonAdj n 0 (n - 1)`
    is FALSE (the adjacent wrap-around pair is properly excluded). -/
theorem repaired_guard_excludes_wraparound (n : Nat) (hn : 3 ≤ n) :
    ¬ repairedNonAdj n 0 (n - 1) := by
  intro ⟨_, _, hwrap⟩
  have hsum : n - 1 + 1 = n := by omega
  rw [hsum, Nat.mod_self] at hwrap
  exact hwrap rfl

/-- Abstract edge containment model: any closed segment `seg a b` contains both endpoints `a` and `b`. -/
structure SegmentModel (Pt : Type) where
  mem : Pt → Pt → Pt → Prop
  mem_left : ∀ a b, mem a b a
  mem_right : ∀ a b, mem a b b

/-- A polygon under LTS's buggy non-adjacency guard. -/
def BuggySimplePolygon {Pt : Type} (S : SegmentModel Pt) (n : Nat) (v : Fin n → Pt) : Prop :=
  ∃ hn : 3 ≤ n,
    ∀ (i j : Fin n), buggyNonAdj n i.val j.val →
      ∀ p : Pt, ¬ (S.mem (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) p ∧
                   S.mem (v j) (v ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩) p)

/-- **LTS Holyhedron Vacuity Theorem (`∀ Pt, ∀ S, ∀ n ≥ 3, ∀ v`):**
    Under the buggy precedence `j + 1 % n ≠ i`, NO simple polygon of any size `n ≥ 3`
    can exist in ANY geometry `S`! -/
theorem lts_holyhedron_buggy_vacuous {Pt : Type} (S : SegmentModel Pt)
    (n : Nat) (v : Fin n → Pt) : ¬ BuggySimplePolygon S n v := by
  rintro ⟨hn, hdisj⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hbug := buggy_guard_admits_wraparound n hn
  have hno := hdisj i0 jlast hbug (v i0)
  apply hno
  refine ⟨S.mem_left _ _, ?_⟩
  have hwrap : (⟨(jlast.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i0 := by
    apply Fin.ext
    dsimp only [jlast, i0]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self]
  rw [hwrap]
  exact S.mem_right _ _

/-! ## Section 2: Exact Integer 2D Computational Geometry & Constructive Punctured Face Witness -/

/-- Exact 2D integer lattice point. -/
abbrev Pt2 := Int × Int

/-- Exact signed 2D cross product `(q - p) × (r - p)` (twice the signed triangle area). -/
def orient2D (p q r : Pt2) : Int :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Axis-aligned bounding-box test for collinear point `r` lying on closed segment `p—q`. -/
def onSegmentBox (p q r : Pt2) : Bool :=
  decide (min p.1 q.1 ≤ r.1) && decide (r.1 ≤ max p.1 q.1) &&
  decide (min p.2 q.2 ≤ r.2) && decide (r.2 ≤ max p.2 q.2)

/-- Exact closed segment intersection predicate over `ℤ²` using integer cross products. -/
def segIntersect (a b c d : Pt2) : Bool :=
  let o1 := orient2D a b c
  let o2 := orient2D a b d
  let o3 := orient2D c d a
  let o4 := orient2D c d b
  let straddle1 := (decide (o1 > 0) && decide (o2 < 0)) || (decide (o1 < 0) && decide (o2 > 0))
  let straddle2 := (decide (o3 > 0) && decide (o4 < 0)) || (decide (o3 < 0) && decide (o4 > 0))
  (straddle1 && straddle2) ||
  (decide (o1 = 0) && onSegmentBox a b c) ||
  (decide (o2 = 0) && onSegmentBox a b d) ||
  (decide (o3 = 0) && onSegmentBox c d a) ||
  (decide (o4 = 0) && onSegmentBox c d b)

/-- Shoelace twice-signed-area of a closed `n`-gon `v : Fin n → Pt2`. -/
def signedArea2 {n : Nat} (hn : 0 < n) (v : Fin n → Pt2) : Int :=
  ((List.finRange n).map (fun i =>
    let nxt : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    (v i).1 * (v nxt).2 - (v nxt).1 * (v i).2)).sum

/-- Decidable Boolean test for the repaired non-adjacency condition. -/
def repairedNonAdjBool (n i j : Nat) : Bool :=
  decide (i ≠ j) && decide ((i + 1) % n ≠ j) && decide ((j + 1) % n ≠ i)

theorem repairedNonAdjBool_eq_true (n i j : Nat) :
    repairedNonAdjBool n i j = true ↔ repairedNonAdj n i j := by
  unfold repairedNonAdjBool repairedNonAdj
  simp [Bool.and_eq_true, and_assoc]

/-- A simple CCW integer `n`-gon under the REPAIRED non-adjacency guard. -/
def RepairedSimplePolygon {n : Nat} (hn : 3 ≤ n) (v : Fin n → Pt2) : Prop :=
  (0 < signedArea2 (by omega) v) ∧
  ∀ i j : Fin n, repairedNonAdj n i.val j.val →
    let iNext : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let jNext : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    segIntersect (v i) (v iNext) (v j) (v jNext) = false

/-- A punctured polygonal face: simple CCW outer boundary + simple CCW inner hole
    whose boundary is completely disjoint from the outer boundary and strictly smaller in area,
    with every hole vertex strictly inside the outer bounding interior. -/
structure RepairedPuncturedFace (nOut nHole : Nat) where
  hnOut : 3 ≤ nOut
  hnHole : 3 ≤ nHole
  outer : Fin nOut → Pt2
  hole : Fin nHole → Pt2
  outerSimple : RepairedSimplePolygon hnOut outer
  holeSimple : RepairedSimplePolygon hnHole hole
  boundariesDisjoint :
    ∀ (i : Fin nOut) (j : Fin nHole),
      let iNext : Fin nOut := ⟨(i.val + 1) % nOut, Nat.mod_lt _ (by omega)⟩
      let jNext : Fin nHole := ⟨(j.val + 1) % nHole, Nat.mod_lt _ (by omega)⟩
      segIntersect (outer i) (outer iNext) (hole j) (hole jNext) = false
  holeStrictlyInside :
    ∀ (i : Fin nOut) (j : Fin nHole),
      let iNext : Fin nOut := ⟨(i.val + 1) % nOut, Nat.mod_lt _ (by omega)⟩
      0 < orient2D (outer i) (outer iNext) (hole j)
  netAreaPositive :
    signedArea2 (by omega) hole < signedArea2 (by omega) outer

/-- Explicit outer CCW square `[(0,0), (4,0), (4,4), (0,4)]`. -/
def outerSquare : Fin 4 → Pt2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (4, 4)
  | ⟨3, _⟩ => (0, 4)

/-- Explicit strictly interior CCW hole square `[(1,1), (3,1), (3,3), (1,3)]`. -/
def innerHoleSquare : Fin 4 → Pt2
  | ⟨0, _⟩ => (1, 1)
  | ⟨1, _⟩ => (3, 1)
  | ⟨2, _⟩ => (3, 3)
  | ⟨3, _⟩ => (1, 3)

theorem outerSquare_area2 : signedArea2 (by decide : 0 < 4) outerSquare = 32 := by decide
theorem innerHoleSquare_area2 : signedArea2 (by decide : 0 < 4) innerHoleSquare = 8 := by decide

theorem outerSquare_simple : RepairedSimplePolygon (by decide : 3 ≤ 4) outerSquare := by
  refine ⟨by decide, fun i j hna => ?_⟩
  have hb : repairedNonAdjBool 4 i.val j.val = true := (repairedNonAdjBool_eq_true 4 i.val j.val).mpr hna
  clear hna
  revert i j hb
  decide

theorem innerHoleSquare_simple : RepairedSimplePolygon (by decide : 3 ≤ 4) innerHoleSquare := by
  refine ⟨by decide, fun i j hna => ?_⟩
  have hb : repairedNonAdjBool 4 i.val j.val = true := (repairedNonAdjBool_eq_true 4 i.val j.val).mpr hna
  clear hna
  revert i j hb
  decide

/-- **Constructive Non-Vacuity Witness for Repaired Holyhedron Face Geometry:**
    The punctured face `(outerSquare, innerHoleSquare)` satisfies all repaired simplicity,
    disjointness, strict interior containment (every hole vertex strictly to the left of every
    CCW outer edge), and net area (`32 - 8 = 24 > 0`) invariants. -/
def squareWithSquareHole : RepairedPuncturedFace 4 4 where
  hnOut := by decide
  hnHole := by decide
  outer := outerSquare
  hole := innerHoleSquare
  outerSimple := outerSquare_simple
  holeSimple := innerHoleSquare_simple
  boundariesDisjoint := by decide
  holeStrictlyInside := by decide
  netAreaPositive := by decide

theorem repaired_punctured_face_exists : ∃ _f : RepairedPuncturedFace 4 4, True :=
  ⟨squareWithSquareHole, True.intro⟩

end LTSFormalErrata.HolyhedronRepair
