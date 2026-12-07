-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

/-!
# Erratum E5: Operator-Precedence Wrap-Around Bug & Repair (`wp-...-holyhedron`)

Audits `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean`
at commit `c9fb3b6d83a4` (statement credit `@geoffreybyers`, disproof credit `@grigiq`).
Because `j + 1 % n ≠ i` parses as `j + (1 % n) ≠ i`, wrap-around adjacent edges
`(0, n - 1)` are forced disjoint at shared vertex `v 0`, making `BuggyPolygon n` empty
for all `n`. Repairing to `(j + 1) % n ≠ i` restores non-vacuity (`n = 3` and `n = 4`).
-/

@[expose] public section

namespace LTSErrataCollapse.E5

/-- Exact 2D integer point. -/
abbrev Pt2 := Int × Int

/-- Exact rational closed-segment membership cleared of positive integer denominators. -/
def OnSeg (a b p : Pt2) : Prop :=
  ∃ num den : Int, 0 < den ∧ 0 ≤ num ∧ num ≤ den ∧
    den * p.1 = (den - num) * a.1 + num * b.1 ∧
    den * p.2 = (den - num) * a.2 + num * b.2

theorem onSeg_left (a b : Pt2) : OnSeg a b a :=
  ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩

theorem onSeg_right (a b : Pt2) : OnSeg a b b :=
  ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩

/-- Two segments are disjoint iff no point lies on both. -/
def SegDisjoint (a b c d : Pt2) : Prop :=
  ∀ p : Pt2, ¬ (OnSeg a b p ∧ OnSeg c d p)

/-- Cyclic vertex lookup modulo `n`. -/
def nextIdx (n i : Nat) (hn : 0 < n) : Fin n :=
  ⟨(i + 1) % n, Nat.mod_lt _ hn⟩

/-- **Buggy Polygon Schema (exact mirror of LTS `j + 1 % n ≠ i`):** -/
structure BuggyPolygon (n : Nat) where
  hn : 3 ≤ n
  v : Fin n → Pt2
  nonadj_disjoint :
    ∀ (i j : Fin n),
      i.val ≠ j.val →
      (i.val + 1) % n ≠ j.val →
      j.val + 1 % n ≠ i.val →
      SegDisjoint (v i) (v (nextIdx n i.val (by omega)))
                  (v j) (v (nextIdx n j.val (by omega)))

/-- **Erratum E5 (Precedence Vacuity Theorem):** NO `BuggyPolygon n` exists for any `n`. -/
theorem e5_buggy_polygon_impossible (n : Nat) : ¬ Nonempty (BuggyPolygon n) := by
  intro ⟨P⟩
  have hn3 : 3 ≤ n := P.hn
  have hn0 : 0 < n := by omega
  let i : Fin n := ⟨0, hn0⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  have hne1 : i.val ≠ j.val := by dsimp [i, j]; omega
  have hne2 : (i.val + 1) % n ≠ j.val := by
    dsimp [i, j]
    have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hne3 : j.val + 1 % n ≠ i.val := by
    dsimp [i, j]
    have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hdisj := P.nonadj_disjoint i j hne1 hne2 hne3
  have hwrap : nextIdx n j.val hn0 = i := by
    apply Fin.ext
    dsimp [nextIdx, i, j]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Nat.mod_self]
  rw [hwrap] at hdisj
  exact hdisj (P.v i) ⟨onSeg_left _ _, onSeg_right _ _⟩

/-- **Repaired Polygon Schema:** properly parenthesizes `(j.val + 1) % n ≠ i.val`. -/
structure RepairedPolygon (n : Nat) where
  hn : 3 ≤ n
  v : Fin n → Pt2
  v_inj : ∀ i j : Fin n, v i = v j → i = j
  nonadj_disjoint :
    ∀ (i j : Fin n),
      i.val ≠ j.val →
      (i.val + 1) % n ≠ j.val →
      (j.val + 1) % n ≠ i.val →
      SegDisjoint (v i) (v (nextIdx n i.val (by omega)))
                  (v j) (v (nextIdx n j.val (by omega)))

/-- **Repair Witness E5.1 (Triangle, `n = 3`):** -/
def repairedTriangle : RepairedPolygon 3 where
  hn := Nat.le_refl 3
  v := fun i => match i.val with
    | 0 => (0, 0)
    | 1 => (1, 0)
    | _ => (0, 1)
  v_inj := by
    intro i j h
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    apply Fin.ext; dsimp only
    match iv, jv with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp at h
  nonadj_disjoint := by
    intro i j h1 h2 h3
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp only at h1 h2 h3
    omega

private theorem segDisjoint_y0_y1 (x1 x2 x3 x4 : Int) :
    SegDisjoint (x1, 0) (x2, 0) (x3, 1) (x4, 1) := by
  intro p ⟨⟨n1, d1, hd1, _, _, _, hy1⟩, ⟨n2, d2, hd2, _, _, _, hy2⟩⟩
  dsimp only at hy1 hy2
  have hp0 : p.2 = 0 := by
    have : d1 * p.2 = 0 := by omega
    rcases Int.mul_eq_zero.mp this with h | h
    · omega
    · exact h
  rw [hp0] at hy2
  have : d2 * 0 = 0 := Int.mul_zero d2
  omega

private theorem segDisjoint_x0_x1 (y1 y2 y3 y4 : Int) :
    SegDisjoint (0, y1) (0, y2) (1, y3) (1, y4) := by
  intro p ⟨⟨n1, d1, hd1, _, _, hx1, _⟩, ⟨n2, d2, hd2, _, _, hx2, _⟩⟩
  dsimp only at hx1 hx2
  have hp0 : p.1 = 0 := by
    have : d1 * p.1 = 0 := by omega
    rcases Int.mul_eq_zero.mp this with h | h
    · omega
    · exact h
  rw [hp0] at hx2
  have : d2 * 0 = 0 := Int.mul_zero d2
  omega

private theorem segDisjoint_symm {a b c d : Pt2} (h : SegDisjoint a b c d) :
    SegDisjoint c d a b :=
  fun p ⟨h1, h2⟩ => h p ⟨h2, h1⟩

/-- **Repair Witness E5.2 (Unit Square, `n = 4`):** exercises genuine opposite-edge disjointness. -/
def repairedSquare : RepairedPolygon 4 where
  hn := by omega
  v := fun i => match i.val with
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (1, 1)
    | _ => (0, 1)
  v_inj := by
    intro i j h
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    apply Fin.ext; dsimp only
    match iv, jv with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 3, 3 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp at h
  nonadj_disjoint := by
    intro i j h1 h2 h3
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp only at h1 h2 h3
    match iv, jv with
    | 0, 2 => exact segDisjoint_y0_y1 0 1 1 0
    | 2, 0 => exact segDisjoint_symm (segDisjoint_y0_y1 0 1 1 0)
    | 1, 3 => dsimp [nextIdx]; exact segDisjoint_symm (segDisjoint_x0_x1 1 0 0 1)
    | 3, 1 => dsimp [nextIdx]; exact segDisjoint_x0_x1 1 0 0 1
    | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 2 | 3, 3 =>
      omega

/-- Bundled E5 theorem: buggy schema empty for all `n`, repaired schema inhabited for `3` and `4`. -/
theorem e5_holyhedron_precedence_and_repair :
    (∀ n : Nat, ¬ Nonempty (BuggyPolygon n)) ∧
    Nonempty (RepairedPolygon 3) ∧
    Nonempty (RepairedPolygon 4) :=
  ⟨e5_buggy_polygon_impossible, ⟨repairedTriangle⟩, ⟨repairedSquare⟩⟩

end LTSErrataCollapse.E5
