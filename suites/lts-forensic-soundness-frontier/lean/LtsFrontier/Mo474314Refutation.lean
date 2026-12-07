module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Machine-Checked Refutation of 7-Connectivity on `Mo474314Disproof.graphG` (`LtsFrontier.Mo474314Refutation`)

Verbatim zero-Mathlib, zero-`Classical.choice` formalization of the exact 24-vertex augmented
rhombicuboctahedron `graphR` and the 48-vertex counterexample graph `graphG` from
`lefttosolve2/open-math-agents` (`proofs/mo-474314.lean`, published as Zenodo
`10.5281/zenodo.24770135` by `litangking` / `bian, yv` et al.).

## Headline Theorems Proved Here (Zero `sorry`, Zero `Classical.choice`)
1. `graphR_regular_7` & `graphR_edge_count`: `graphR` has 24 vertices, 84 edges (`4*24 - 12`),
   and is 7-regular.
2. `graphR_four_colorable` & `graphR_not_three_colorable`: Exact chromatic number `χ(graphR) = 4`
   (explicit 4-coloring plus explicit `K_4` witness `{0, 1, 12, 14}`).
3. `graphR_seven_connected`: Constructive Menger certificate (7 internally vertex-disjoint paths
   for all 192 non-adjacent vertex pairs) proving `κ(graphR) = 7` (exact vertex connectivity 7).
4. `graphG_min_degree_7`, `graphG_edge_count`, & `graphG_not_five_colorable`: `graphG` has 48
   vertices, 177 edges, minimum degree 7, and contains a `K_6` clique `{inl 0, inl 1, inl 2,
   inr 3, inr 4, inr 5}` (so it is not 5-colorable).
5. `graphG_not_four_connected` & `graphG_not_seven_connected`: Explicit 3-vertex cut
   `cut3 = [Sum.inl 0, Sum.inl 1, Sum.inl 2]` disconnects `Sum.inl 6` from `Sum.inr 6` in
   `graphG` (proved by structural induction on graph walks!).
6. `graphG_three_connected`: Deleting ANY set of at most 2 vertices leaves `graphG` connected,
   establishing **exact vertex connectivity `κ(graphG) = 3`** (not 4, 5, 6, or 7!).

Hence `Mo474314Disproof.graphG` refutes ONLY the weaker right disjunct (`minDegree = 7`) of
`statements/mo-474314.lean` and leaves MathOverflow 474314's headline question (*Is every
7-vertex-connected 1-planar graph 5-colorable?*) completely open.
-/

namespace LtsFrontier.Mo474314Refutation

@[expose] public section

/-! ## Section 1: Generic Constructive Graph Connectivity & Coloring Primitives -/

/-- A walk from `u` to `v` in a graph `adj` avoiding every vertex in `S`. -/
inductive WalkAvoids {α : Type} (adj : α → α → Bool) (S : List α) : α → α → Prop where
  | refl (u : α) (hu : u ∉ S) : WalkAvoids adj S u u
  | step {u w v : α} (hu : u ∉ S) (hadj : adj u w = true) (rest : WalkAvoids adj S w v) :
      WalkAvoids adj S u v

theorem walkAvoids_trans {α : Type} {adj : α → α → Bool} {S : List α} {u w v : α}
    (h1 : WalkAvoids adj S u w) (h2 : WalkAvoids adj S w v) : WalkAvoids adj S u v := by
  induction h1 with
  | refl _ _ => exact h2
  | step hu hadj _ ih => exact WalkAvoids.step hu hadj (ih h2)

theorem walkAvoids_symm {α : Type} {adj : α → α → Bool}
    (hsym : ∀ a b, adj a b = adj b a) {S : List α} {u v : α}
    (h : WalkAvoids adj S u v) : WalkAvoids adj S v u := by
  induction h with
  | refl u hu => exact WalkAvoids.refl u hu
  | @step u w v hu hadj rest ih =>
    have hw : w ∉ S := by
      cases rest with
      | refl _ hw => exact hw
      | step hw _ _ => exact hw
    have hba : adj w u = true := by rw [hsym]; exact hadj
    exact walkAvoids_trans ih (WalkAvoids.step hw hba (WalkAvoids.refl u hu))

/-- A finite graph on `α` is `k`-vertex-connected (connectivity condition: remains connected
after removing any list `S` of strictly fewer than `k` vertices). -/
def VertexConnected {α : Type} (adj : α → α → Bool) (k : Nat) : Prop :=
  ∀ S : List α, S.length < k → ∀ u v : α, u ∉ S → v ∉ S → WalkAvoids adj S u v

/-- A valid `k`-coloring of a finite graph. -/
def ValidColoring {α : Type} (adj : α → α → Bool) (k : Nat) (c : α → Fin k) : Prop :=
  ∀ u v : α, adj u v = true → c u ≠ c v

/-- Purely constructive single-element list removal (zero `Classical.choice`). -/
def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseOne x ys

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ S : List α, x ∈ S → (eraseOne x S).length + 1 = S.length
  | [], h => nomatch h
  | y :: ys, h => by
    unfold eraseOne
    by_cases hxy : x = y
    · simp only [hxy, ite_true, List.length_cons]
    · simp only [hxy, ite_false, List.length_cons]
      have hys : x ∈ ys := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hxy
        · exact h'
      have ih := length_eraseOne_of_mem x ys hys
      omega

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {x y : α} (hne : y ≠ x) :
    ∀ S : List α, y ∈ S → y ∈ eraseOne x S
  | [], h => nomatch h
  | z :: zs, h => by
    unfold eraseOne
    by_cases hxz : x = z
    · simp only [hxz, ite_true]
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd hxz.symm hne
      · exact h'
    · simp only [hxz, ite_false]
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem z (mem_eraseOne_of_ne hne zs h')

/-- Constructive pigeonhole on pairwise-disjoint lists: if every list in `buckets` intersects `S`,
then `buckets.length ≤ S.length`. Zero `Classical.choice`! -/
theorem disjoint_buckets_hitting_le_length {α : Type} [DecidableEq α] :
    ∀ (buckets : List (List α)) (S : List α),
      buckets.flatten.Nodup →
      (∀ b ∈ buckets, ∃ x ∈ b, x ∈ S) →
      buckets.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | b :: bs, S, hnodup, hhit => by
    obtain ⟨x, hxb, hxS⟩ := hhit b (List.mem_cons_self ..)
    have hnot_in_bs : ∀ b' ∈ bs, x ∉ b' := by
      intro b' hb' hxb'
      rw [List.flatten_cons, List.nodup_append] at hnodup
      exact hnodup.2.2 x hxb x (List.mem_flatten.mpr ⟨b', hb', hxb'⟩) rfl
    have hnodup_bs : bs.flatten.Nodup := by
      rw [List.flatten_cons, List.nodup_append] at hnodup
      exact hnodup.2.1
    have hhit_bs : ∀ b' ∈ bs, ∃ y ∈ b', y ∈ eraseOne x S := by
      intro b' hb'
      obtain ⟨y, hyb', hyS⟩ := hhit b' (List.mem_cons_of_mem b hb')
      have hyx : y ≠ x := fun heq => hnot_in_bs b' hb' (heq ▸ hyb')
      exact ⟨y, hyb', mem_eraseOne_of_ne hyx S hyS⟩
    have ih := disjoint_buckets_hitting_le_length bs (eraseOne x S) hnodup_bs hhit_bs
    have hlen := length_eraseOne_of_mem x S hxS
    simp only [List.length_cons]
    omega

/-- Purely constructive Boolean list membership (zero `Classical.choice`). -/
def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

theorem memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ l : List α, memBool x l = true ↔ x ∈ l
  | [] => by simp [memBool]
  | y :: ys => by
    unfold memBool
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ite_false, List.mem_cons, false_or]
      exact memBool_eq_true_iff x ys

/-- Purely constructive Boolean pairwise-distinctness check (`Nodup`). -/
def nodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !memBool x xs && nodupBool xs

theorem nodup_of_nodupBool {α : Type} [DecidableEq α] :
    ∀ l : List α, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool xs h.2⟩
    intro hmem
    have h1 := (memBool_eq_true_iff x xs).mpr hmem
    rw [h.1] at h1
    exact Bool.noConfusion h1

/-- Purely constructive check whether a list `b` is completely disjoint from `S` (zero `Classical.choice`). -/
theorem listDisjointDec {α : Type} [DecidableEq α] (S : List α) :
    ∀ b : List α, (∃ x ∈ b, x ∈ S) ∨ (∀ x ∈ b, x ∉ S)
  | [] => Or.inr (fun _ h => nomatch h)
  | x :: xs =>
    if hx : memBool x S = true then
      Or.inl ⟨x, List.mem_cons_self .., (memBool_eq_true_iff x S).mp hx⟩
    else
      match listDisjointDec S xs with
      | Or.inl ⟨y, hy, hyS⟩ => Or.inl ⟨y, List.mem_cons_of_mem x hy, hyS⟩
      | Or.inr hall =>
        Or.inr (fun y hy hyS => by
          rcases List.mem_cons.mp hy with rfl | hys
          · exact hx ((memBool_eq_true_iff y S).mpr hyS)
          · exact hall y hys hyS)

private theorem buckets_hit_or_disjoint {α : Type} [DecidableEq α] (S : List α) :
    ∀ buckets : List (List α),
      (∃ b ∈ buckets, ∀ x ∈ b, x ∉ S) ∨ (∀ b ∈ buckets, ∃ x ∈ b, x ∈ S)
  | [] => Or.inr (fun _ h => nomatch h)
  | b :: bs =>
    match listDisjointDec S b with
    | Or.inr hdisj => Or.inl ⟨b, List.mem_cons_self .., hdisj⟩
    | Or.inl hhit =>
      match buckets_hit_or_disjoint S bs with
      | Or.inl ⟨b', hb', hd'⟩ => Or.inl ⟨b', List.mem_cons_of_mem b hb', hd'⟩
      | Or.inr hall =>
        Or.inr (fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hbs
          · exact hhit
          · exact hall b' hbs)

/-- Constructive Menger selection lemma: given `k` pairwise-disjoint lists of internal vertices and
a cut `S` of length `< k`, at least one list is completely disjoint from `S` (ZERO `Classical.choice`!). -/
theorem exists_disjoint_bucket {α : Type} [DecidableEq α]
    (buckets : List (List α)) (S : List α)
    (hnodup : buckets.flatten.Nodup) (hlt : S.length < buckets.length) :
    ∃ b ∈ buckets, ∀ x ∈ b, x ∉ S := by
  match buckets_hit_or_disjoint S buckets with
  | Or.inl h => exact h
  | Or.inr hall_hit =>
    have hle := disjoint_buckets_hitting_le_length buckets S hnodup hall_hit
    omega

/-- Extract internal vertices of a path `[u, x₁, ..., xᵣ, v]`: drops head and last element. -/
def pathInternal {α : Type} : List α → List α
  | [] => []
  | _ :: rest => rest.dropLast

/-- Check that every consecutive pair in a list is adjacent in `adj`. -/
def isChain {α : Type} (adj : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => adj a b && isChain adj (b :: rest)

/-- Check that `p` is a valid path from `u` to `v` in `adj`. -/
def isValidPath {α : Type} [DecidableEq α] (adj : α → α → Bool) (u v : α) (p : List α) : Bool :=
  match p with
  | [] => false
  | [_] => false
  | a :: rest => decide (a = u) && decide (rest.getLast? = some v) && isChain adj (a :: rest)

theorem walkAvoids_of_chain {α : Type} {adj : α → α → Bool} {S : List α} :
    ∀ (l : List α) (u v : α),
      l ≠ [] →
      l.head? = some u →
      l.getLast? = some v →
      isChain adj l = true →
      u ∉ S →
      v ∉ S →
      (∀ x ∈ pathInternal l, x ∉ S) →
      WalkAvoids adj S u v
  | [], _, _, hne, _, _, _, _, _, _ => absurd rfl hne
  | [a], u, v, _, hh, hl, _, hu, _, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact WalkAvoids.refl a hu
  | a :: b :: rest, u, v, _, hh, hl, hch, hu, hv, hint => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [isChain, Bool.and_eq_true] at hch
    have hlast : (b :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hl
    have hbS : b ∉ S := by
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact hv
      | cons c cs =>
        apply hint b
        simp [pathInternal]
    have hint_tail : ∀ x ∈ pathInternal (b :: rest), x ∉ S := by
      intro x hx
      apply hint x
      cases rest with
      | nil => simp [pathInternal] at hx
      | cons c cs =>
        simp only [pathInternal, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cs)] at hx ⊢
        exact List.mem_cons_of_mem b hx
    exact WalkAvoids.step hu hch.1
      (walkAvoids_of_chain (b :: rest) b v (List.cons_ne_nil b rest) rfl hlast hch.2 hbS hv hint_tail)

theorem walkAvoids_of_validPath {α : Type} [DecidableEq α] {adj : α → α → Bool} {S : List α}
    {u v : α} {p : List α}
    (hvalid : isValidPath adj u v p = true)
    (hu : u ∉ S) (hv : v ∉ S)
    (hint : ∀ x ∈ pathInternal p, x ∉ S) :
    WalkAvoids adj S u v := by
  cases p with
  | nil => simp [isValidPath] at hvalid
  | cons a rest =>
    cases rest with
    | nil => simp [isValidPath] at hvalid
    | cons b bs =>
      simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      obtain ⟨⟨rfl, hlast⟩, hch⟩ := hvalid
      exact walkAvoids_of_chain (a :: b :: bs) a v (List.cons_ne_nil a (b :: bs)) rfl
        (by simpa [List.getLast?_cons_cons] using hlast) hch hu hv hint

/-- Boolean certificate checker for a list of `k` internally vertex-disjoint paths from `u` to `v`. -/
def checkMengerCert {α : Type} [DecidableEq α] (adj : α → α → Bool) (k : Nat)
    (u v : α) (paths : List (List α)) : Bool :=
  (paths.length == k) &&
  paths.all (fun p => isValidPath adj u v p) &&
  nodupBool (paths.map pathInternal).flatten

theorem walkAvoids_of_mengerCert {α : Type} [DecidableEq α] {adj : α → α → Bool} {k : Nat}
    {u v : α} {paths : List (List α)}
    (hcert : checkMengerCert adj k u v paths = true)
    {S : List α} (hS : S.length < k) (hu : u ∉ S) (hv : v ∉ S) :
    WalkAvoids adj S u v := by
  simp only [checkMengerCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  obtain ⟨⟨hlen, hall⟩, hnodupB⟩ := hcert
  have hnodup : (paths.map pathInternal).flatten.Nodup := nodup_of_nodupBool _ hnodupB
  have hlt : S.length < (paths.map pathInternal).length := by
    rw [List.length_map, hlen]; exact hS
  obtain ⟨b, hb_mem, hb_disj⟩ := exists_disjoint_bucket (paths.map pathInternal) S hnodup hlt
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hb_mem
  exact walkAvoids_of_validPath (hall p hp_mem) hu hv hb_disj

/-! ## Section 2: Verbatim 24-Vertex Augmented Rhombicuboctahedron `graphR` -/

/-- Adjacency list of the 24-vertex 7-regular 1-planar augmented rhombicuboctahedron `graphR`
verbatim from `lefttosolve2/open-math-agents/proofs/mo-474314.lean`. -/
def adjListR (u : Fin 24) : List (Fin 24) :=
  match u.val with
  | 0 => [1, 2, 10, 12, 14, 18, 22]
  | 1 => [0, 2, 12, 13, 14, 20, 23]
  | 2 => [0, 1, 18, 20, 21, 22, 23]
  | 3 => [4, 5, 7, 11, 15, 17, 19]
  | 4 => [3, 5, 6, 9, 15, 16, 17]
  | 5 => [3, 4, 6, 7, 8, 9, 11]
  | 6 => [4, 5, 7, 8, 9, 10, 12]
  | 7 => [3, 5, 6, 8, 11, 13, 14]
  | 8 => [5, 6, 7, 10, 12, 13, 14]
  | 9 => [4, 5, 6, 10, 15, 16, 18]
  | 10 => [0, 6, 8, 9, 12, 16, 18]
  | 11 => [3, 5, 7, 13, 17, 19, 20]
  | 12 => [0, 1, 6, 8, 10, 14, 18]
  | 13 => [1, 7, 8, 11, 14, 19, 20]
  | 14 => [0, 1, 7, 8, 12, 13, 20]
  | 15 => [3, 4, 9, 16, 17, 21, 22]
  | 16 => [4, 9, 10, 15, 18, 21, 22]
  | 17 => [3, 4, 11, 15, 19, 21, 23]
  | 18 => [0, 2, 9, 10, 12, 16, 22]
  | 19 => [3, 11, 13, 17, 20, 21, 23]
  | 20 => [1, 2, 11, 13, 14, 19, 23]
  | 21 => [2, 15, 16, 17, 19, 22, 23]
  | 22 => [0, 2, 15, 16, 18, 21, 23]
  | 23 => [1, 2, 17, 19, 20, 21, 22]
  | _ => []

def adjR (u v : Fin 24) : Bool := memBool v (adjListR u)

def degR (u : Fin 24) : Nat := ((List.finRange 24).filter (adjR u)).length

theorem adjR_symm : ∀ u v : Fin 24, adjR u v = adjR v u := by decide

theorem adjR_loopless : ∀ u : Fin 24, adjR u u = false := by decide

theorem graphR_regular_7 : ∀ u : Fin 24, degR u = 7 := by decide

/-- Total undirected edge count of `graphR`: `84 = 4 * 24 - 12`, attaining the Huang–Zhang
(arXiv:2605.06378) sharp extremal bound for 7-connected 1-planar graphs. -/
def edgeCountR : Nat :=
  ((List.finRange 24).foldl (fun acc u => acc + degR u) 0) / 2

theorem graphR_edge_count : edgeCountR = 84 := by decide

/-- Explicit valid 4-coloring of `graphR`. -/
def colorR (u : Fin 24) : Fin 4 :=
  match u.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2
  | 6 => 0 | 7 => 3 | 8 => 1 | 9 => 3 | 10 => 2 | 11 => 1
  | 12 => 3 | 13 => 0 | 14 => 2 | 15 => 2 | 16 => 0 | 17 => 3
  | 18 => 1 | 19 => 2 | 20 => 3 | 21 => 1 | 22 => 3 | 23 => 0
  | _ => 0

theorem graphR_four_colorable : ValidColoring adjR 4 colorR := by
  intro u v; revert u v; decide

/-- `graphR` contains a `K_4` clique `{0, 1, 12, 14}`, hence is not 3-colorable (`χ(graphR) = 4`). -/
theorem graphR_not_three_colorable : ¬ ∃ c : Fin 24 → Fin 3, ValidColoring adjR 3 c := by
  rintro ⟨c, hc⟩
  have h01 : (c 0).val ≠ (c 1).val := fun h => hc 0 1 (by decide) (Fin.ext h)
  have h012 : (c 0).val ≠ (c 12).val := fun h => hc 0 12 (by decide) (Fin.ext h)
  have h014 : (c 0).val ≠ (c 14).val := fun h => hc 0 14 (by decide) (Fin.ext h)
  have h112 : (c 1).val ≠ (c 12).val := fun h => hc 1 12 (by decide) (Fin.ext h)
  have h114 : (c 1).val ≠ (c 14).val := fun h => hc 1 14 (by decide) (Fin.ext h)
  have h1214 : (c 12).val ≠ (c 14).val := fun h => hc 12 14 (by decide) (Fin.ext h)
  have := (c 0).isLt; have := (c 1).isLt; have := (c 12).isLt; have := (c 14).isLt
  omega

/-- Constructive Menger 7-disjoint-path table for all 192 non-adjacent pairs `(u < v)` of `graphR`. -/
def mengerTableR (u v : Fin 24) : List (List (Fin 24)) :=
  match u.val, v.val with

  | 0, 3 => [[0, 1, 13, 11, 3], [0, 2, 20, 19, 3], [0, 10, 6, 4, 3], [0, 12, 8, 5, 3], [0, 14, 7, 3], [0, 18, 16, 21, 17, 3], [0, 22, 15, 3]]
  | 0, 4 => [[0, 1, 23, 17, 4], [0, 2, 21, 16, 4], [0, 10, 6, 4], [0, 12, 8, 5, 4], [0, 14, 7, 3, 4], [0, 18, 9, 4], [0, 22, 15, 4]]
  | 0, 5 => [[0, 1, 13, 11, 5], [0, 2, 21, 16, 4, 5], [0, 10, 6, 5], [0, 12, 8, 5], [0, 14, 7, 5], [0, 18, 9, 5], [0, 22, 15, 3, 5]]
  | 0, 6 => [[0, 1, 13, 8, 6], [0, 2, 20, 11, 5, 6], [0, 10, 6], [0, 12, 6], [0, 14, 7, 6], [0, 18, 9, 6], [0, 22, 15, 4, 6]]
  | 0, 7 => [[0, 1, 13, 7], [0, 2, 20, 11, 7], [0, 10, 6, 7], [0, 12, 8, 7], [0, 14, 7], [0, 18, 9, 5, 7], [0, 22, 15, 3, 7]]
  | 0, 8 => [[0, 1, 13, 8], [0, 2, 20, 11, 7, 8], [0, 10, 8], [0, 12, 8], [0, 14, 8], [0, 18, 9, 5, 8], [0, 22, 15, 4, 6, 8]]
  | 0, 9 => [[0, 1, 23, 17, 4, 9], [0, 2, 21, 16, 9], [0, 10, 9], [0, 12, 6, 9], [0, 14, 7, 5, 9], [0, 18, 9], [0, 22, 15, 9]]
  | 0, 11 => [[0, 1, 13, 11], [0, 2, 20, 11], [0, 10, 16, 21, 19, 11], [0, 12, 6, 5, 11], [0, 14, 7, 11], [0, 18, 9, 4, 17, 11], [0, 22, 15, 3, 11]]
  | 0, 13 => [[0, 1, 13], [0, 2, 20, 13], [0, 10, 8, 13], [0, 12, 6, 7, 13], [0, 14, 13], [0, 18, 9, 5, 11, 13], [0, 22, 21, 19, 13]]
  | 0, 15 => [[0, 1, 23, 17, 15], [0, 2, 21, 15], [0, 10, 9, 15], [0, 12, 6, 4, 15], [0, 14, 7, 3, 15], [0, 18, 16, 15], [0, 22, 15]]
  | 0, 16 => [[0, 1, 23, 17, 15, 16], [0, 2, 21, 16], [0, 10, 16], [0, 12, 6, 4, 16], [0, 14, 7, 5, 9, 16], [0, 18, 16], [0, 22, 16]]
  | 0, 17 => [[0, 1, 23, 17], [0, 2, 21, 17], [0, 10, 6, 4, 17], [0, 12, 8, 13, 19, 17], [0, 14, 7, 3, 17], [0, 18, 9, 5, 11, 17], [0, 22, 15, 17]]
  | 0, 19 => [[0, 1, 13, 19], [0, 2, 20, 19], [0, 10, 6, 4, 17, 19], [0, 12, 8, 5, 11, 19], [0, 14, 7, 3, 19], [0, 18, 16, 21, 19], [0, 22, 23, 19]]
  | 0, 20 => [[0, 1, 20], [0, 2, 20], [0, 10, 8, 13, 20], [0, 12, 6, 5, 11, 20], [0, 14, 20], [0, 18, 16, 21, 19, 20], [0, 22, 23, 20]]
  | 0, 21 => [[0, 1, 23, 21], [0, 2, 21], [0, 10, 16, 21], [0, 12, 6, 4, 17, 21], [0, 14, 13, 19, 21], [0, 18, 9, 15, 21], [0, 22, 21]]
  | 0, 23 => [[0, 1, 23], [0, 2, 23], [0, 10, 16, 21, 23], [0, 12, 6, 4, 17, 23], [0, 14, 20, 23], [0, 18, 9, 5, 3, 19, 23], [0, 22, 23]]
  | 1, 3 => [[1, 0, 22, 15, 3], [1, 2, 21, 19, 3], [1, 12, 6, 4, 3], [1, 13, 7, 3], [1, 14, 8, 5, 3], [1, 20, 11, 3], [1, 23, 17, 3]]
  | 1, 4 => [[1, 0, 10, 9, 4], [1, 2, 18, 16, 4], [1, 12, 6, 4], [1, 13, 7, 3, 4], [1, 14, 8, 5, 4], [1, 20, 19, 21, 15, 4], [1, 23, 17, 4]]
  | 1, 5 => [[1, 0, 10, 9, 5], [1, 2, 18, 16, 4, 5], [1, 12, 6, 5], [1, 13, 7, 5], [1, 14, 8, 5], [1, 20, 11, 5], [1, 23, 17, 3, 5]]
  | 1, 6 => [[1, 0, 10, 6], [1, 2, 18, 9, 6], [1, 12, 6], [1, 13, 7, 6], [1, 14, 8, 6], [1, 20, 11, 5, 6], [1, 23, 17, 4, 6]]
  | 1, 7 => [[1, 0, 10, 8, 7], [1, 2, 18, 9, 5, 7], [1, 12, 6, 7], [1, 13, 7], [1, 14, 7], [1, 20, 11, 7], [1, 23, 17, 3, 7]]
  | 1, 8 => [[1, 0, 10, 8], [1, 2, 18, 9, 6, 8], [1, 12, 8], [1, 13, 8], [1, 14, 8], [1, 20, 11, 5, 8], [1, 23, 17, 3, 7, 8]]
  | 1, 9 => [[1, 0, 10, 9], [1, 2, 18, 9], [1, 12, 6, 9], [1, 13, 19, 21, 16, 9], [1, 14, 7, 5, 9], [1, 20, 11, 3, 15, 9], [1, 23, 17, 4, 9]]
  | 1, 10 => [[1, 0, 10], [1, 2, 18, 10], [1, 12, 10], [1, 13, 8, 10], [1, 14, 7, 6, 10], [1, 20, 11, 5, 9, 10], [1, 23, 21, 16, 10]]
  | 1, 11 => [[1, 0, 22, 15, 3, 11], [1, 2, 21, 19, 11], [1, 12, 6, 5, 11], [1, 13, 11], [1, 14, 7, 11], [1, 20, 11], [1, 23, 17, 11]]
  | 1, 15 => [[1, 0, 22, 15], [1, 2, 21, 15], [1, 12, 6, 4, 15], [1, 13, 7, 3, 15], [1, 14, 8, 10, 16, 15], [1, 20, 11, 5, 9, 15], [1, 23, 17, 15]]
  | 1, 16 => [[1, 0, 10, 16], [1, 2, 18, 16], [1, 12, 6, 4, 16], [1, 13, 7, 3, 15, 16], [1, 14, 8, 5, 9, 16], [1, 20, 19, 21, 16], [1, 23, 22, 16]]
  | 1, 17 => [[1, 0, 22, 15, 17], [1, 2, 21, 17], [1, 12, 6, 4, 17], [1, 13, 11, 17], [1, 14, 7, 3, 17], [1, 20, 19, 17], [1, 23, 17]]
  | 1, 18 => [[1, 0, 18], [1, 2, 18], [1, 12, 18], [1, 13, 8, 10, 18], [1, 14, 7, 5, 9, 18], [1, 20, 19, 21, 16, 18], [1, 23, 22, 18]]
  | 1, 19 => [[1, 0, 22, 15, 17, 19], [1, 2, 21, 19], [1, 12, 6, 5, 11, 19], [1, 13, 19], [1, 14, 7, 3, 19], [1, 20, 19], [1, 23, 19]]
  | 1, 21 => [[1, 0, 22, 21], [1, 2, 21], [1, 12, 10, 16, 21], [1, 13, 19, 21], [1, 14, 7, 3, 15, 21], [1, 20, 11, 17, 21], [1, 23, 21]]
  | 1, 22 => [[1, 0, 22], [1, 2, 22], [1, 12, 18, 22], [1, 13, 19, 21, 22], [1, 14, 7, 3, 15, 22], [1, 20, 11, 5, 4, 16, 22], [1, 23, 22]]
  | 2, 3 => [[2, 0, 14, 7, 3], [2, 1, 13, 19, 3], [2, 18, 9, 5, 3], [2, 20, 11, 3], [2, 21, 15, 3], [2, 22, 16, 4, 3], [2, 23, 17, 3]]
  | 2, 4 => [[2, 0, 10, 6, 4], [2, 1, 12, 8, 5, 4], [2, 18, 9, 4], [2, 20, 11, 3, 4], [2, 21, 15, 4], [2, 22, 16, 4], [2, 23, 17, 4]]
  | 2, 5 => [[2, 0, 10, 6, 5], [2, 1, 12, 8, 5], [2, 18, 9, 5], [2, 20, 11, 5], [2, 21, 15, 3, 5], [2, 22, 16, 4, 5], [2, 23, 19, 13, 7, 5]]
  | 2, 6 => [[2, 0, 10, 6], [2, 1, 12, 6], [2, 18, 9, 6], [2, 20, 11, 5, 6], [2, 21, 19, 13, 8, 6], [2, 22, 15, 4, 6], [2, 23, 17, 3, 7, 6]]
  | 2, 7 => [[2, 0, 14, 7], [2, 1, 13, 7], [2, 18, 9, 5, 7], [2, 20, 11, 7], [2, 21, 15, 3, 7], [2, 22, 16, 10, 8, 7], [2, 23, 17, 4, 6, 7]]
  | 2, 8 => [[2, 0, 10, 8], [2, 1, 12, 8], [2, 18, 9, 5, 8], [2, 20, 14, 8], [2, 21, 15, 3, 7, 8], [2, 22, 16, 4, 6, 8], [2, 23, 19, 13, 8]]
  | 2, 9 => [[2, 0, 10, 9], [2, 1, 12, 6, 9], [2, 18, 9], [2, 20, 11, 5, 9], [2, 21, 15, 9], [2, 22, 16, 9], [2, 23, 17, 4, 9]]
  | 2, 10 => [[2, 0, 10], [2, 1, 12, 10], [2, 18, 10], [2, 20, 13, 8, 10], [2, 21, 16, 10], [2, 22, 15, 9, 10], [2, 23, 17, 4, 6, 10]]
  | 2, 11 => [[2, 0, 14, 7, 11], [2, 1, 13, 11], [2, 18, 9, 5, 11], [2, 20, 11], [2, 21, 17, 11], [2, 22, 15, 3, 11], [2, 23, 19, 11]]
  | 2, 12 => [[2, 0, 12], [2, 1, 12], [2, 18, 12], [2, 20, 14, 12], [2, 21, 16, 10, 12], [2, 22, 15, 4, 6, 12], [2, 23, 19, 13, 8, 12]]
  | 2, 13 => [[2, 0, 14, 13], [2, 1, 13], [2, 18, 10, 8, 13], [2, 20, 13], [2, 21, 19, 13], [2, 22, 15, 3, 7, 13], [2, 23, 17, 11, 13]]
  | 2, 14 => [[2, 0, 14], [2, 1, 14], [2, 18, 12, 14], [2, 20, 14], [2, 21, 19, 13, 14], [2, 22, 15, 3, 7, 14], [2, 23, 17, 4, 5, 8, 14]]
  | 2, 15 => [[2, 0, 10, 16, 15], [2, 1, 12, 6, 4, 15], [2, 18, 9, 15], [2, 20, 11, 3, 15], [2, 21, 15], [2, 22, 15], [2, 23, 17, 15]]
  | 2, 16 => [[2, 0, 10, 16], [2, 1, 12, 6, 9, 16], [2, 18, 16], [2, 20, 11, 3, 15, 16], [2, 21, 16], [2, 22, 16], [2, 23, 17, 4, 16]]
  | 2, 17 => [[2, 0, 14, 7, 3, 17], [2, 1, 13, 19, 17], [2, 18, 9, 4, 17], [2, 20, 11, 17], [2, 21, 17], [2, 22, 15, 17], [2, 23, 17]]
  | 2, 19 => [[2, 0, 14, 7, 11, 19], [2, 1, 13, 19], [2, 18, 9, 4, 17, 19], [2, 20, 19], [2, 21, 19], [2, 22, 15, 3, 19], [2, 23, 19]]
  | 3, 6 => [[3, 4, 6], [3, 5, 6], [3, 7, 6], [3, 11, 13, 8, 6], [3, 15, 9, 6], [3, 17, 21, 16, 10, 6], [3, 19, 20, 1, 12, 6]]
  | 3, 8 => [[3, 4, 6, 8], [3, 5, 8], [3, 7, 8], [3, 11, 13, 8], [3, 15, 9, 10, 8], [3, 17, 23, 1, 12, 8], [3, 19, 20, 14, 8]]
  | 3, 9 => [[3, 4, 9], [3, 5, 9], [3, 7, 6, 9], [3, 11, 13, 8, 10, 9], [3, 15, 9], [3, 17, 21, 16, 9], [3, 19, 20, 2, 18, 9]]
  | 3, 10 => [[3, 4, 16, 10], [3, 5, 8, 10], [3, 7, 6, 10], [3, 11, 13, 1, 0, 10], [3, 15, 9, 10], [3, 17, 21, 2, 18, 10], [3, 19, 20, 14, 12, 10]]
  | 3, 12 => [[3, 4, 6, 12], [3, 5, 8, 12], [3, 7, 14, 12], [3, 11, 13, 1, 12], [3, 15, 9, 10, 12], [3, 17, 21, 2, 0, 12], [3, 19, 23, 22, 18, 12]]
  | 3, 13 => [[3, 4, 6, 12, 14, 13], [3, 5, 8, 13], [3, 7, 13], [3, 11, 13], [3, 15, 21, 2, 20, 13], [3, 17, 23, 1, 13], [3, 19, 13]]
  | 3, 14 => [[3, 4, 6, 12, 14], [3, 5, 8, 14], [3, 7, 14], [3, 11, 13, 14], [3, 15, 22, 0, 14], [3, 17, 23, 1, 14], [3, 19, 20, 14]]
  | 3, 16 => [[3, 4, 16], [3, 5, 9, 16], [3, 7, 6, 10, 16], [3, 11, 20, 2, 18, 16], [3, 15, 16], [3, 17, 21, 16], [3, 19, 23, 22, 16]]
  | 3, 18 => [[3, 4, 9, 18], [3, 5, 6, 10, 18], [3, 7, 8, 12, 18], [3, 11, 20, 2, 18], [3, 15, 16, 18], [3, 17, 21, 22, 18], [3, 19, 13, 1, 0, 18]]
  | 3, 20 => [[3, 4, 6, 12, 1, 20], [3, 5, 8, 14, 20], [3, 7, 13, 20], [3, 11, 20], [3, 15, 21, 2, 20], [3, 17, 23, 20], [3, 19, 20]]
  | 3, 21 => [[3, 4, 16, 21], [3, 5, 9, 18, 22, 21], [3, 7, 13, 1, 23, 21], [3, 11, 20, 2, 21], [3, 15, 21], [3, 17, 21], [3, 19, 21]]
  | 3, 22 => [[3, 4, 16, 22], [3, 5, 9, 18, 22], [3, 7, 14, 0, 22], [3, 11, 20, 2, 22], [3, 15, 22], [3, 17, 21, 22], [3, 19, 23, 22]]
  | 3, 23 => [[3, 4, 16, 22, 23], [3, 5, 9, 18, 2, 23], [3, 7, 13, 1, 23], [3, 11, 20, 23], [3, 15, 21, 23], [3, 17, 23], [3, 19, 23]]
  | 4, 7 => [[4, 3, 7], [4, 5, 7], [4, 6, 7], [4, 9, 10, 8, 7], [4, 15, 21, 19, 13, 7], [4, 16, 18, 0, 14, 7], [4, 17, 11, 7]]
  | 4, 8 => [[4, 3, 7, 8], [4, 5, 8], [4, 6, 8], [4, 9, 10, 8], [4, 15, 22, 0, 14, 8], [4, 16, 18, 12, 8], [4, 17, 11, 13, 8]]
  | 4, 10 => [[4, 3, 7, 14, 12, 10], [4, 5, 8, 10], [4, 6, 10], [4, 9, 10], [4, 15, 22, 0, 10], [4, 16, 10], [4, 17, 21, 2, 18, 10]]
  | 4, 11 => [[4, 3, 11], [4, 5, 11], [4, 6, 7, 11], [4, 9, 10, 8, 13, 11], [4, 15, 21, 19, 11], [4, 16, 18, 2, 20, 11], [4, 17, 11]]
  | 4, 12 => [[4, 3, 7, 14, 12], [4, 5, 8, 12], [4, 6, 12], [4, 9, 10, 12], [4, 15, 22, 0, 12], [4, 16, 18, 12], [4, 17, 23, 1, 12]]
  | 4, 13 => [[4, 3, 19, 13], [4, 5, 8, 13], [4, 6, 7, 13], [4, 9, 10, 0, 1, 13], [4, 15, 21, 2, 20, 13], [4, 16, 18, 12, 14, 13], [4, 17, 11, 13]]
  | 4, 14 => [[4, 3, 7, 14], [4, 5, 8, 14], [4, 6, 12, 14], [4, 9, 10, 0, 14], [4, 15, 21, 2, 1, 14], [4, 16, 22, 23, 20, 14], [4, 17, 11, 13, 14]]
  | 4, 18 => [[4, 3, 7, 14, 0, 18], [4, 5, 8, 12, 18], [4, 6, 10, 18], [4, 9, 18], [4, 15, 22, 18], [4, 16, 18], [4, 17, 21, 2, 18]]
  | 4, 19 => [[4, 3, 19], [4, 5, 11, 19], [4, 6, 7, 13, 19], [4, 9, 18, 2, 20, 19], [4, 15, 21, 19], [4, 16, 22, 23, 19], [4, 17, 19]]
  | 4, 20 => [[4, 3, 11, 20], [4, 5, 7, 13, 20], [4, 6, 8, 14, 20], [4, 9, 18, 2, 20], [4, 15, 21, 23, 20], [4, 16, 10, 0, 1, 20], [4, 17, 19, 20]]
  | 4, 21 => [[4, 3, 19, 21], [4, 5, 11, 20, 23, 21], [4, 6, 10, 0, 22, 21], [4, 9, 18, 2, 21], [4, 15, 21], [4, 16, 21], [4, 17, 21]]
  | 4, 22 => [[4, 3, 19, 23, 22], [4, 5, 11, 20, 2, 22], [4, 6, 10, 0, 22], [4, 9, 18, 22], [4, 15, 22], [4, 16, 22], [4, 17, 21, 22]]
  | 4, 23 => [[4, 3, 19, 23], [4, 5, 11, 20, 23], [4, 6, 12, 1, 23], [4, 9, 18, 2, 23], [4, 15, 21, 23], [4, 16, 22, 23], [4, 17, 23]]
  | 5, 10 => [[5, 3, 15, 22, 18, 10], [5, 4, 16, 10], [5, 6, 10], [5, 7, 14, 0, 10], [5, 8, 10], [5, 9, 10], [5, 11, 13, 1, 12, 10]]
  | 5, 12 => [[5, 3, 15, 22, 0, 12], [5, 4, 16, 18, 12], [5, 6, 12], [5, 7, 14, 12], [5, 8, 12], [5, 9, 10, 12], [5, 11, 13, 1, 12]]
  | 5, 13 => [[5, 3, 19, 13], [5, 4, 17, 23, 20, 13], [5, 6, 12, 1, 13], [5, 7, 13], [5, 8, 13], [5, 9, 10, 0, 14, 13], [5, 11, 13]]
  | 5, 14 => [[5, 3, 19, 20, 14], [5, 4, 17, 23, 1, 14], [5, 6, 12, 14], [5, 7, 14], [5, 8, 14], [5, 9, 10, 0, 14], [5, 11, 13, 14]]
  | 5, 15 => [[5, 3, 15], [5, 4, 15], [5, 6, 10, 16, 15], [5, 7, 13, 19, 21, 15], [5, 8, 12, 0, 22, 15], [5, 9, 15], [5, 11, 17, 15]]
  | 5, 16 => [[5, 3, 15, 16], [5, 4, 16], [5, 6, 10, 16], [5, 7, 14, 0, 22, 16], [5, 8, 12, 18, 16], [5, 9, 16], [5, 11, 17, 21, 16]]
  | 5, 17 => [[5, 3, 17], [5, 4, 17], [5, 6, 10, 16, 21, 17], [5, 7, 13, 19, 17], [5, 8, 12, 1, 23, 17], [5, 9, 15, 17], [5, 11, 17]]
  | 5, 18 => [[5, 3, 15, 22, 18], [5, 4, 16, 18], [5, 6, 10, 18], [5, 7, 14, 0, 18], [5, 8, 12, 18], [5, 9, 18], [5, 11, 20, 2, 18]]
  | 5, 19 => [[5, 3, 19], [5, 4, 17, 19], [5, 6, 12, 1, 23, 19], [5, 7, 13, 19], [5, 8, 14, 20, 19], [5, 9, 15, 21, 19], [5, 11, 19]]
  | 5, 20 => [[5, 3, 19, 20], [5, 4, 17, 23, 20], [5, 6, 12, 1, 20], [5, 7, 13, 20], [5, 8, 14, 20], [5, 9, 18, 2, 20], [5, 11, 20]]
  | 5, 21 => [[5, 3, 15, 21], [5, 4, 16, 21], [5, 6, 10, 0, 22, 21], [5, 7, 13, 19, 21], [5, 8, 12, 1, 23, 21], [5, 9, 18, 2, 21], [5, 11, 17, 21]]
  | 5, 22 => [[5, 3, 15, 22], [5, 4, 16, 22], [5, 6, 10, 0, 22], [5, 7, 13, 1, 2, 22], [5, 8, 14, 20, 23, 22], [5, 9, 18, 22], [5, 11, 17, 21, 22]]
  | 5, 23 => [[5, 3, 17, 23], [5, 4, 15, 21, 23], [5, 6, 12, 1, 23], [5, 7, 13, 20, 23], [5, 8, 10, 0, 2, 23], [5, 9, 16, 22, 23], [5, 11, 19, 23]]
  | 6, 11 => [[6, 4, 3, 11], [6, 5, 11], [6, 7, 11], [6, 8, 13, 11], [6, 9, 15, 17, 11], [6, 10, 16, 21, 19, 11], [6, 12, 1, 20, 11]]
  | 6, 13 => [[6, 4, 3, 19, 13], [6, 5, 11, 13], [6, 7, 13], [6, 8, 13], [6, 9, 18, 2, 20, 13], [6, 10, 0, 14, 13], [6, 12, 1, 13]]
  | 6, 14 => [[6, 4, 3, 19, 20, 14], [6, 5, 11, 13, 14], [6, 7, 14], [6, 8, 14], [6, 9, 18, 2, 1, 14], [6, 10, 0, 14], [6, 12, 14]]
  | 6, 15 => [[6, 4, 15], [6, 5, 3, 15], [6, 7, 11, 17, 15], [6, 8, 13, 19, 21, 15], [6, 9, 15], [6, 10, 16, 15], [6, 12, 0, 22, 15]]
  | 6, 16 => [[6, 4, 16], [6, 5, 3, 15, 16], [6, 7, 11, 17, 21, 16], [6, 8, 14, 0, 22, 16], [6, 9, 16], [6, 10, 16], [6, 12, 18, 16]]
  | 6, 17 => [[6, 4, 17], [6, 5, 3, 17], [6, 7, 11, 17], [6, 8, 13, 19, 17], [6, 9, 15, 17], [6, 10, 16, 21, 17], [6, 12, 1, 23, 17]]
  | 6, 18 => [[6, 4, 16, 18], [6, 5, 3, 15, 22, 18], [6, 7, 14, 0, 18], [6, 8, 13, 1, 2, 18], [6, 9, 18], [6, 10, 18], [6, 12, 18]]
  | 6, 19 => [[6, 4, 3, 19], [6, 5, 11, 19], [6, 7, 13, 19], [6, 8, 14, 20, 19], [6, 9, 15, 17, 19], [6, 10, 16, 21, 19], [6, 12, 1, 23, 19]]
  | 6, 20 => [[6, 4, 3, 19, 20], [6, 5, 11, 20], [6, 7, 13, 20], [6, 8, 14, 20], [6, 9, 18, 2, 20], [6, 10, 0, 22, 23, 20], [6, 12, 1, 20]]
  | 6, 21 => [[6, 4, 15, 21], [6, 5, 3, 17, 21], [6, 7, 11, 19, 21], [6, 8, 13, 1, 23, 21], [6, 9, 16, 21], [6, 10, 0, 2, 21], [6, 12, 18, 22, 21]]
  | 6, 22 => [[6, 4, 15, 22], [6, 5, 3, 17, 21, 22], [6, 7, 11, 19, 23, 22], [6, 8, 13, 1, 2, 22], [6, 9, 16, 22], [6, 10, 0, 22], [6, 12, 18, 22]]
  | 6, 23 => [[6, 4, 17, 23], [6, 5, 3, 19, 23], [6, 7, 11, 20, 23], [6, 8, 13, 1, 23], [6, 9, 15, 21, 23], [6, 10, 0, 2, 23], [6, 12, 18, 22, 23]]
  | 7, 9 => [[7, 3, 4, 9], [7, 5, 9], [7, 6, 9], [7, 8, 10, 9], [7, 11, 17, 15, 9], [7, 13, 19, 21, 16, 9], [7, 14, 0, 18, 9]]
  | 7, 10 => [[7, 3, 4, 16, 10], [7, 5, 9, 10], [7, 6, 10], [7, 8, 10], [7, 11, 20, 2, 18, 10], [7, 13, 1, 12, 10], [7, 14, 0, 10]]
  | 7, 12 => [[7, 3, 4, 16, 18, 12], [7, 5, 9, 10, 12], [7, 6, 12], [7, 8, 12], [7, 11, 20, 2, 0, 12], [7, 13, 1, 12], [7, 14, 12]]
  | 7, 15 => [[7, 3, 15], [7, 5, 4, 15], [7, 6, 9, 15], [7, 8, 10, 16, 15], [7, 11, 17, 15], [7, 13, 19, 21, 15], [7, 14, 0, 22, 15]]
  | 7, 16 => [[7, 3, 4, 16], [7, 5, 9, 16], [7, 6, 10, 16], [7, 8, 12, 18, 16], [7, 11, 17, 15, 16], [7, 13, 19, 21, 16], [7, 14, 0, 22, 16]]
  | 7, 17 => [[7, 3, 17], [7, 5, 4, 17], [7, 6, 9, 15, 17], [7, 8, 10, 16, 21, 17], [7, 11, 17], [7, 13, 19, 17], [7, 14, 1, 23, 17]]
  | 7, 18 => [[7, 3, 4, 16, 18], [7, 5, 9, 18], [7, 6, 10, 18], [7, 8, 12, 18], [7, 11, 20, 2, 18], [7, 13, 1, 23, 22, 18], [7, 14, 0, 18]]
  | 7, 19 => [[7, 3, 19], [7, 5, 4, 17, 19], [7, 6, 9, 15, 21, 19], [7, 8, 12, 1, 23, 19], [7, 11, 19], [7, 13, 19], [7, 14, 20, 19]]
  | 7, 20 => [[7, 3, 19, 20], [7, 5, 4, 17, 23, 20], [7, 6, 12, 1, 20], [7, 8, 10, 0, 2, 20], [7, 11, 20], [7, 13, 20], [7, 14, 20]]
  | 7, 21 => [[7, 3, 15, 21], [7, 5, 4, 16, 21], [7, 6, 9, 18, 22, 21], [7, 8, 12, 1, 23, 21], [7, 11, 17, 21], [7, 13, 19, 21], [7, 14, 0, 2, 21]]
  | 7, 22 => [[7, 3, 15, 22], [7, 5, 4, 16, 22], [7, 6, 9, 18, 22], [7, 8, 10, 0, 22], [7, 11, 17, 21, 22], [7, 13, 1, 2, 22], [7, 14, 20, 23, 22]]
  | 7, 23 => [[7, 3, 17, 23], [7, 5, 4, 15, 21, 23], [7, 6, 9, 16, 22, 23], [7, 8, 10, 0, 2, 23], [7, 11, 19, 23], [7, 13, 1, 23], [7, 14, 20, 23]]
  | 8, 9 => [[8, 5, 9], [8, 6, 9], [8, 7, 3, 4, 9], [8, 10, 9], [8, 12, 18, 9], [8, 13, 11, 17, 15, 9], [8, 14, 0, 22, 16, 9]]
  | 8, 11 => [[8, 5, 11], [8, 6, 4, 3, 11], [8, 7, 11], [8, 10, 9, 15, 17, 11], [8, 12, 1, 23, 19, 11], [8, 13, 11], [8, 14, 20, 11]]
  | 8, 15 => [[8, 5, 3, 15], [8, 6, 4, 15], [8, 7, 11, 17, 15], [8, 10, 9, 15], [8, 12, 18, 16, 15], [8, 13, 19, 21, 15], [8, 14, 0, 22, 15]]
  | 8, 16 => [[8, 5, 4, 16], [8, 6, 9, 16], [8, 7, 3, 15, 16], [8, 10, 16], [8, 12, 18, 16], [8, 13, 19, 21, 16], [8, 14, 0, 22, 16]]
  | 8, 17 => [[8, 5, 3, 17], [8, 6, 4, 17], [8, 7, 11, 17], [8, 10, 9, 15, 17], [8, 12, 1, 23, 17], [8, 13, 19, 17], [8, 14, 0, 2, 21, 17]]
  | 8, 18 => [[8, 5, 9, 18], [8, 6, 4, 16, 18], [8, 7, 3, 15, 22, 18], [8, 10, 18], [8, 12, 18], [8, 13, 1, 2, 18], [8, 14, 0, 18]]
  | 8, 19 => [[8, 5, 3, 19], [8, 6, 4, 17, 19], [8, 7, 11, 19], [8, 10, 16, 21, 19], [8, 12, 1, 23, 19], [8, 13, 19], [8, 14, 20, 19]]
  | 8, 20 => [[8, 5, 11, 20], [8, 6, 4, 17, 23, 20], [8, 7, 3, 19, 20], [8, 10, 0, 2, 20], [8, 12, 1, 20], [8, 13, 20], [8, 14, 20]]
  | 8, 21 => [[8, 5, 9, 18, 22, 21], [8, 6, 4, 17, 21], [8, 7, 3, 15, 21], [8, 10, 16, 21], [8, 12, 0, 2, 21], [8, 13, 19, 21], [8, 14, 1, 23, 21]]
  | 8, 22 => [[8, 5, 3, 15, 22], [8, 6, 4, 16, 22], [8, 7, 11, 17, 21, 22], [8, 10, 0, 22], [8, 12, 18, 22], [8, 13, 1, 2, 22], [8, 14, 20, 23, 22]]
  | 8, 23 => [[8, 5, 9, 16, 22, 23], [8, 6, 4, 15, 21, 23], [8, 7, 3, 17, 23], [8, 10, 0, 2, 23], [8, 12, 1, 23], [8, 13, 19, 23], [8, 14, 20, 23]]
  | 9, 11 => [[9, 4, 3, 11], [9, 5, 11], [9, 6, 7, 11], [9, 10, 8, 13, 11], [9, 15, 17, 11], [9, 16, 21, 19, 11], [9, 18, 2, 20, 11]]
  | 9, 12 => [[9, 4, 3, 7, 14, 12], [9, 5, 8, 12], [9, 6, 12], [9, 10, 12], [9, 15, 22, 0, 12], [9, 16, 21, 2, 1, 12], [9, 18, 12]]
  | 9, 13 => [[9, 4, 3, 11, 13], [9, 5, 7, 13], [9, 6, 8, 13], [9, 10, 0, 1, 13], [9, 15, 17, 19, 13], [9, 16, 21, 2, 20, 13], [9, 18, 12, 14, 13]]
  | 9, 14 => [[9, 4, 3, 11, 13, 14], [9, 5, 7, 14], [9, 6, 8, 14], [9, 10, 0, 14], [9, 15, 17, 19, 20, 14], [9, 16, 21, 2, 1, 14], [9, 18, 12, 14]]
  | 9, 17 => [[9, 4, 17], [9, 5, 3, 17], [9, 6, 7, 11, 17], [9, 10, 8, 13, 19, 17], [9, 15, 17], [9, 16, 21, 17], [9, 18, 2, 23, 17]]
  | 9, 19 => [[9, 4, 3, 19], [9, 5, 11, 19], [9, 6, 7, 13, 19], [9, 10, 0, 1, 23, 19], [9, 15, 17, 19], [9, 16, 21, 19], [9, 18, 2, 20, 19]]
  | 9, 20 => [[9, 4, 3, 19, 20], [9, 5, 11, 20], [9, 6, 7, 13, 20], [9, 10, 0, 1, 20], [9, 15, 17, 23, 20], [9, 16, 21, 2, 20], [9, 18, 12, 14, 20]]
  | 9, 21 => [[9, 4, 17, 21], [9, 5, 3, 19, 21], [9, 6, 12, 1, 23, 21], [9, 10, 0, 22, 21], [9, 15, 21], [9, 16, 21], [9, 18, 2, 21]]
  | 9, 22 => [[9, 4, 17, 21, 22], [9, 5, 3, 19, 23, 22], [9, 6, 12, 1, 2, 22], [9, 10, 0, 22], [9, 15, 22], [9, 16, 22], [9, 18, 22]]
  | 9, 23 => [[9, 4, 17, 23], [9, 5, 3, 19, 23], [9, 6, 12, 1, 23], [9, 10, 0, 14, 20, 23], [9, 15, 21, 23], [9, 16, 22, 23], [9, 18, 2, 23]]
  | 10, 11 => [[10, 0, 1, 13, 11], [10, 6, 5, 11], [10, 8, 7, 11], [10, 9, 4, 3, 11], [10, 12, 14, 20, 11], [10, 16, 15, 17, 11], [10, 18, 2, 21, 19, 11]]
  | 10, 13 => [[10, 0, 1, 13], [10, 6, 7, 13], [10, 8, 13], [10, 9, 5, 11, 13], [10, 12, 14, 13], [10, 16, 21, 19, 13], [10, 18, 2, 20, 13]]
  | 10, 14 => [[10, 0, 14], [10, 6, 7, 14], [10, 8, 14], [10, 9, 5, 11, 13, 14], [10, 12, 14], [10, 16, 21, 19, 20, 14], [10, 18, 2, 1, 14]]
  | 10, 15 => [[10, 0, 22, 15], [10, 6, 4, 15], [10, 8, 5, 3, 15], [10, 9, 15], [10, 12, 1, 23, 17, 15], [10, 16, 15], [10, 18, 2, 21, 15]]
  | 10, 17 => [[10, 0, 1, 23, 17], [10, 6, 4, 17], [10, 8, 5, 3, 17], [10, 9, 15, 17], [10, 12, 14, 7, 11, 17], [10, 16, 21, 17], [10, 18, 2, 20, 19, 17]]
  | 10, 19 => [[10, 0, 22, 15, 17, 19], [10, 6, 4, 3, 19], [10, 8, 13, 19], [10, 9, 5, 11, 19], [10, 12, 1, 20, 19], [10, 16, 21, 19], [10, 18, 2, 23, 19]]
  | 10, 20 => [[10, 0, 1, 20], [10, 6, 5, 11, 20], [10, 8, 13, 20], [10, 9, 4, 17, 23, 20], [10, 12, 14, 20], [10, 16, 21, 19, 20], [10, 18, 2, 20]]
  | 10, 21 => [[10, 0, 2, 21], [10, 6, 4, 17, 21], [10, 8, 13, 19, 21], [10, 9, 15, 21], [10, 12, 1, 23, 21], [10, 16, 21], [10, 18, 22, 21]]
  | 10, 22 => [[10, 0, 22], [10, 6, 4, 17, 21, 22], [10, 8, 13, 19, 23, 22], [10, 9, 15, 22], [10, 12, 1, 2, 22], [10, 16, 22], [10, 18, 22]]
  | 10, 23 => [[10, 0, 1, 23], [10, 6, 4, 17, 23], [10, 8, 13, 19, 23], [10, 9, 15, 22, 23], [10, 12, 14, 20, 23], [10, 16, 21, 23], [10, 18, 2, 23]]
  | 11, 12 => [[11, 3, 4, 9, 10, 12], [11, 5, 6, 12], [11, 7, 8, 12], [11, 13, 1, 12], [11, 17, 15, 16, 18, 12], [11, 19, 21, 2, 0, 12], [11, 20, 14, 12]]
  | 11, 14 => [[11, 3, 4, 6, 12, 14], [11, 5, 8, 14], [11, 7, 14], [11, 13, 14], [11, 17, 23, 1, 14], [11, 19, 21, 2, 0, 14], [11, 20, 14]]
  | 11, 15 => [[11, 3, 15], [11, 5, 4, 15], [11, 7, 6, 9, 15], [11, 13, 8, 10, 16, 15], [11, 17, 15], [11, 19, 21, 15], [11, 20, 2, 22, 15]]
  | 11, 16 => [[11, 3, 4, 16], [11, 5, 9, 16], [11, 7, 6, 10, 16], [11, 13, 1, 0, 22, 16], [11, 17, 15, 16], [11, 19, 21, 16], [11, 20, 2, 18, 16]]
  | 11, 18 => [[11, 3, 4, 16, 18], [11, 5, 9, 18], [11, 7, 6, 10, 18], [11, 13, 1, 0, 18], [11, 17, 15, 22, 18], [11, 19, 21, 2, 18], [11, 20, 14, 12, 18]]
  | 11, 21 => [[11, 3, 15, 21], [11, 5, 4, 16, 21], [11, 7, 14, 0, 22, 21], [11, 13, 1, 23, 21], [11, 17, 21], [11, 19, 21], [11, 20, 2, 21]]
  | 11, 22 => [[11, 3, 15, 22], [11, 5, 4, 16, 22], [11, 7, 14, 0, 22], [11, 13, 1, 12, 18, 22], [11, 17, 21, 22], [11, 19, 23, 22], [11, 20, 2, 22]]
  | 11, 23 => [[11, 3, 15, 21, 23], [11, 5, 4, 16, 22, 23], [11, 7, 14, 0, 2, 23], [11, 13, 1, 23], [11, 17, 23], [11, 19, 23], [11, 20, 23]]
  | 12, 13 => [[12, 0, 2, 20, 13], [12, 1, 13], [12, 6, 7, 13], [12, 8, 13], [12, 10, 9, 5, 11, 13], [12, 14, 13], [12, 18, 16, 21, 19, 13]]
  | 12, 15 => [[12, 0, 22, 15], [12, 1, 2, 21, 15], [12, 6, 4, 15], [12, 8, 5, 3, 15], [12, 10, 9, 15], [12, 14, 7, 11, 17, 15], [12, 18, 16, 15]]
  | 12, 16 => [[12, 0, 22, 16], [12, 1, 2, 21, 16], [12, 6, 4, 16], [12, 8, 5, 9, 16], [12, 10, 16], [12, 14, 7, 3, 15, 16], [12, 18, 16]]
  | 12, 17 => [[12, 0, 2, 20, 19, 17], [12, 1, 23, 17], [12, 6, 4, 17], [12, 8, 5, 3, 17], [12, 10, 9, 15, 17], [12, 14, 7, 11, 17], [12, 18, 16, 21, 17]]
  | 12, 19 => [[12, 0, 2, 21, 19], [12, 1, 13, 19], [12, 6, 4, 3, 19], [12, 8, 5, 11, 19], [12, 10, 9, 15, 17, 19], [12, 14, 20, 19], [12, 18, 22, 23, 19]]
  | 12, 20 => [[12, 0, 2, 20], [12, 1, 20], [12, 6, 5, 11, 20], [12, 8, 13, 20], [12, 10, 16, 21, 19, 20], [12, 14, 20], [12, 18, 22, 23, 20]]
  | 12, 21 => [[12, 0, 2, 21], [12, 1, 23, 21], [12, 6, 4, 15, 21], [12, 8, 13, 19, 21], [12, 10, 16, 21], [12, 14, 7, 3, 17, 21], [12, 18, 22, 21]]
  | 12, 22 => [[12, 0, 22], [12, 1, 2, 22], [12, 6, 4, 15, 22], [12, 8, 13, 19, 21, 22], [12, 10, 16, 22], [12, 14, 20, 23, 22], [12, 18, 22]]
  | 12, 23 => [[12, 0, 2, 23], [12, 1, 23], [12, 6, 4, 17, 23], [12, 8, 13, 19, 23], [12, 10, 16, 21, 23], [12, 14, 20, 23], [12, 18, 22, 23]]
  | 13, 15 => [[13, 1, 0, 22, 15], [13, 7, 3, 15], [13, 8, 5, 4, 15], [13, 11, 17, 15], [13, 14, 12, 6, 9, 15], [13, 19, 21, 15], [13, 20, 2, 18, 16, 15]]
  | 13, 16 => [[13, 1, 23, 17, 15, 16], [13, 7, 3, 4, 16], [13, 8, 10, 16], [13, 11, 5, 9, 16], [13, 14, 0, 18, 16], [13, 19, 21, 16], [13, 20, 2, 22, 16]]
  | 13, 17 => [[13, 1, 23, 17], [13, 7, 3, 17], [13, 8, 5, 4, 17], [13, 11, 17], [13, 14, 0, 22, 15, 17], [13, 19, 17], [13, 20, 2, 21, 17]]
  | 13, 18 => [[13, 1, 0, 18], [13, 7, 5, 9, 18], [13, 8, 10, 18], [13, 11, 3, 15, 22, 18], [13, 14, 12, 18], [13, 19, 21, 16, 18], [13, 20, 2, 18]]
  | 13, 21 => [[13, 1, 2, 21], [13, 7, 3, 15, 21], [13, 8, 10, 16, 21], [13, 11, 17, 21], [13, 14, 0, 22, 21], [13, 19, 21], [13, 20, 23, 21]]
  | 13, 22 => [[13, 1, 0, 22], [13, 7, 3, 15, 22], [13, 8, 10, 16, 22], [13, 11, 17, 23, 22], [13, 14, 12, 18, 22], [13, 19, 21, 22], [13, 20, 2, 22]]
  | 13, 23 => [[13, 1, 23], [13, 7, 3, 15, 21, 23], [13, 8, 10, 16, 22, 23], [13, 11, 17, 23], [13, 14, 0, 2, 23], [13, 19, 23], [13, 20, 23]]
  | 14, 15 => [[14, 0, 22, 15], [14, 1, 2, 18, 16, 15], [14, 7, 3, 15], [14, 8, 5, 4, 15], [14, 12, 6, 9, 15], [14, 13, 11, 17, 15], [14, 20, 19, 21, 15]]
  | 14, 16 => [[14, 0, 10, 16], [14, 1, 2, 21, 16], [14, 7, 3, 4, 16], [14, 8, 5, 9, 16], [14, 12, 18, 16], [14, 13, 11, 17, 15, 16], [14, 20, 23, 22, 16]]
  | 14, 17 => [[14, 0, 2, 21, 17], [14, 1, 23, 17], [14, 7, 3, 17], [14, 8, 5, 4, 17], [14, 12, 6, 9, 15, 17], [14, 13, 11, 17], [14, 20, 19, 17]]
  | 14, 18 => [[14, 0, 18], [14, 1, 2, 18], [14, 7, 5, 9, 18], [14, 8, 10, 18], [14, 12, 18], [14, 13, 19, 21, 16, 18], [14, 20, 23, 22, 18]]
  | 14, 19 => [[14, 0, 2, 21, 19], [14, 1, 23, 19], [14, 7, 3, 19], [14, 8, 5, 11, 19], [14, 12, 6, 4, 17, 19], [14, 13, 19], [14, 20, 19]]
  | 14, 21 => [[14, 0, 2, 21], [14, 1, 23, 21], [14, 7, 3, 15, 21], [14, 8, 10, 16, 21], [14, 12, 18, 22, 21], [14, 13, 19, 21], [14, 20, 11, 17, 21]]
  | 14, 22 => [[14, 0, 22], [14, 1, 2, 22], [14, 7, 3, 15, 22], [14, 8, 10, 16, 22], [14, 12, 18, 22], [14, 13, 19, 21, 22], [14, 20, 23, 22]]
  | 14, 23 => [[14, 0, 2, 23], [14, 1, 23], [14, 7, 3, 17, 23], [14, 8, 10, 16, 21, 23], [14, 12, 18, 22, 23], [14, 13, 19, 23], [14, 20, 23]]
  | 15, 18 => [[15, 3, 5, 8, 12, 18], [15, 4, 6, 10, 18], [15, 9, 18], [15, 16, 18], [15, 17, 23, 1, 0, 18], [15, 21, 2, 18], [15, 22, 18]]
  | 15, 19 => [[15, 3, 19], [15, 4, 5, 11, 19], [15, 9, 6, 7, 13, 19], [15, 16, 18, 2, 20, 19], [15, 17, 19], [15, 21, 19], [15, 22, 23, 19]]
  | 15, 20 => [[15, 3, 11, 20], [15, 4, 5, 7, 13, 20], [15, 9, 6, 8, 14, 20], [15, 16, 10, 0, 1, 20], [15, 17, 19, 20], [15, 21, 2, 20], [15, 22, 23, 20]]
  | 15, 23 => [[15, 3, 19, 23], [15, 4, 5, 11, 20, 23], [15, 9, 18, 2, 23], [15, 16, 10, 0, 1, 23], [15, 17, 23], [15, 21, 23], [15, 22, 23]]
  | 16, 17 => [[16, 4, 17], [16, 9, 5, 3, 17], [16, 10, 6, 7, 11, 17], [16, 15, 17], [16, 18, 2, 20, 19, 17], [16, 21, 17], [16, 22, 23, 17]]
  | 16, 19 => [[16, 4, 3, 19], [16, 9, 5, 11, 19], [16, 10, 8, 13, 19], [16, 15, 17, 19], [16, 18, 2, 20, 19], [16, 21, 19], [16, 22, 23, 19]]
  | 16, 20 => [[16, 4, 6, 8, 14, 20], [16, 9, 5, 7, 13, 20], [16, 10, 0, 1, 20], [16, 15, 3, 11, 20], [16, 18, 2, 20], [16, 21, 19, 20], [16, 22, 23, 20]]
  | 16, 23 => [[16, 4, 17, 23], [16, 9, 5, 11, 20, 23], [16, 10, 0, 1, 23], [16, 15, 3, 19, 23], [16, 18, 2, 23], [16, 21, 23], [16, 22, 23]]
  | 17, 18 => [[17, 3, 5, 6, 10, 18], [17, 4, 9, 18], [17, 11, 7, 8, 12, 18], [17, 15, 16, 18], [17, 19, 13, 1, 0, 18], [17, 21, 2, 18], [17, 23, 22, 18]]
  | 17, 20 => [[17, 3, 7, 13, 20], [17, 4, 5, 8, 14, 20], [17, 11, 20], [17, 15, 22, 0, 1, 20], [17, 19, 20], [17, 21, 2, 20], [17, 23, 20]]
  | 17, 22 => [[17, 3, 5, 9, 18, 22], [17, 4, 16, 22], [17, 11, 20, 2, 22], [17, 15, 22], [17, 19, 13, 1, 0, 22], [17, 21, 22], [17, 23, 22]]
  | 18, 19 => [[18, 0, 1, 13, 19], [18, 2, 20, 19], [18, 9, 4, 17, 19], [18, 10, 6, 5, 11, 19], [18, 12, 8, 7, 3, 19], [18, 16, 21, 19], [18, 22, 23, 19]]
  | 18, 20 => [[18, 0, 1, 20], [18, 2, 20], [18, 9, 5, 11, 20], [18, 10, 8, 13, 20], [18, 12, 14, 20], [18, 16, 21, 19, 20], [18, 22, 23, 20]]
  | 18, 21 => [[18, 0, 1, 23, 21], [18, 2, 21], [18, 9, 15, 21], [18, 10, 6, 4, 17, 21], [18, 12, 8, 13, 19, 21], [18, 16, 21], [18, 22, 21]]
  | 18, 23 => [[18, 0, 1, 23], [18, 2, 23], [18, 9, 4, 17, 23], [18, 10, 8, 13, 19, 23], [18, 12, 14, 20, 23], [18, 16, 21, 23], [18, 22, 23]]
  | 19, 22 => [[19, 3, 15, 22], [19, 11, 5, 9, 18, 22], [19, 13, 1, 0, 22], [19, 17, 4, 16, 22], [19, 20, 2, 22], [19, 21, 22], [19, 23, 22]]
  | 20, 21 => [[20, 1, 0, 22, 21], [20, 2, 21], [20, 11, 17, 21], [20, 13, 7, 3, 15, 21], [20, 14, 8, 10, 16, 21], [20, 19, 21], [20, 23, 21]]
  | 20, 22 => [[20, 1, 0, 22], [20, 2, 22], [20, 11, 3, 15, 22], [20, 13, 8, 10, 16, 22], [20, 14, 12, 18, 22], [20, 19, 21, 22], [20, 23, 22]]
  | _, _ => []

theorem mengerTableR_valid :
    ∀ u v : Fin 24, u.val < v.val → adjR u v = false →
      checkMengerCert adjR 7 u v (mengerTableR u v) = true := by
  decide

/-- **Theorem M1 (`graphR` is 7-Vertex-Connected).**
Deleting any set `S` of strictly fewer than 7 vertices from `graphR` leaves `graphR` connected. -/
theorem graphR_seven_connected : VertexConnected adjR 7 := by
  intro S hS u v hu hv
  by_cases huv : u = v
  · subst huv; exact WalkAvoids.refl u hu
  · by_cases hadj : adjR u v = true
    · exact WalkAvoids.step hu hadj (WalkAvoids.refl v hv)
    · have hfalse : adjR u v = false := Bool.eq_false_iff.mpr hadj
      by_cases hlt : u.val < v.val
      · exact walkAvoids_of_mengerCert (mengerTableR_valid u v hlt hfalse) hS hu hv
      · have hgt : v.val < u.val := by
          have hne : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
          omega
        have hfalse' : adjR v u = false := by rw [adjR_symm]; exact hfalse
        have hwalk := walkAvoids_of_mengerCert (mengerTableR_valid v u hgt hfalse') hS hv hu
        exact walkAvoids_symm adjR_symm hwalk

/-- `graphR` is not 8-connected (deleting the 7 neighbors of vertex `0` isolates vertex `0`). -/
theorem graphR_not_eight_connected : ¬ VertexConnected adjR 8 := by
  intro hconn
  have h0not : (0 : Fin 24) ∉ adjListR 0 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  have h3not : (3 : Fin 24) ∉ adjListR 0 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  have hwalk := hconn (adjListR 0) (by decide) 0 3 h0not h3not
  cases hwalk with
  | @step _ w _ _ hadj rest =>
    have hmem : w ∈ adjListR 0 := (memBool_eq_true_iff w (adjListR 0)).mp hadj
    cases rest with
    | refl _ hnot => exact hnot hmem
    | step hnot _ _ => exact hnot hmem

/-! ## Section 3: Verbatim 48-Vertex Counterexample `Mo474314Disproof.graphG` -/

abbrev V48 := Fin 24 ⊕ Fin 24

def isA (u : Fin 24) : Bool := decide (u.val < 3)
def isB (v : Fin 24) : Bool := decide (3 ≤ v.val ∧ v.val < 6)

/-- Verbatim adjacency function of `Mo474314Disproof.graphG` from `proofs/mo-474314.lean`. -/
def adjG : V48 → V48 → Bool
  | Sum.inl u, Sum.inl v => adjR u v
  | Sum.inr u, Sum.inr v => adjR u v
  | Sum.inl u, Sum.inr v => isA u && isB v
  | Sum.inr u, Sum.inl v => isB u && isA v

def allV48 : List V48 :=
  (List.finRange 24).map Sum.inl ++ (List.finRange 24).map Sum.inr

def degG (x : V48) : Nat := (allV48.filter (adjG x)).length

theorem adjG_symm : ∀ x y : V48, adjG x y = adjG y x := by
  intro x y
  cases x <;> cases y <;> simp only [adjG]
  · exact adjR_symm _ _
  · exact Bool.and_comm _ _
  · exact Bool.and_comm _ _
  · exact adjR_symm _ _

theorem adjG_loopless : ∀ x : V48, adjG x x = false := by
  intro x
  cases x <;> simp only [adjG, adjR_loopless]

theorem graphG_min_degree_ge_7 : ∀ x : V48, 7 ≤ degG x := by
  intro x
  cases x with
  | inl u => revert u; decide
  | inr u => revert u; decide

theorem graphG_deg_inl6_eq_7 : degG (Sum.inl 6) = 7 := by decide

def edgeCountG : Nat := (allV48.foldl (fun acc x => acc + degG x) 0) / 2

theorem graphG_edge_count : edgeCountG = 177 := by decide

/-- Explicit `K_6` clique in `graphG`: `{inl 0, inl 1, inl 2, inr 3, inr 4, inr 5}`. -/
def k6Verts : Fin 6 → V48
  | ⟨0, _⟩ => Sum.inl 0
  | ⟨1, _⟩ => Sum.inl 1
  | ⟨2, _⟩ => Sum.inl 2
  | ⟨3, _⟩ => Sum.inr 3
  | ⟨4, _⟩ => Sum.inr 4
  | ⟨5, _⟩ => Sum.inr 5

theorem graphG_has_K6 : ∀ i j : Fin 6, i ≠ j → adjG (k6Verts i) (k6Verts j) = true := by
  decide

/-- `graphG` is NOT 5-colorable (pigeonhole on the 6-clique `k6Verts`). -/
theorem graphG_not_five_colorable : ¬ ∃ c : V48 → Fin 5, ValidColoring adjG 5 c := by
  rintro ⟨c, hc⟩
  have hne : ∀ i j : Fin 6, i ≠ j → (c (k6Verts i)).val ≠ (c (k6Verts j)).val :=
    fun i j hij heq => hc _ _ (graphG_has_K6 i j hij) (Fin.ext heq)
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide); have h04 := hne 0 4 (by decide); have h05 := hne 0 5 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide)
  have h14 := hne 1 4 (by decide); have h15 := hne 1 5 (by decide)
  have h23 := hne 2 3 (by decide); have h24 := hne 2 4 (by decide); have h25 := hne 2 5 (by decide)
  have h34 := hne 3 4 (by decide); have h35 := hne 3 5 (by decide)
  have h45 := hne 4 5 (by decide)
  have := (c (k6Verts 0)).isLt; have := (c (k6Verts 1)).isLt; have := (c (k6Verts 2)).isLt
  have := (c (k6Verts 3)).isLt; have := (c (k6Verts 4)).isLt; have := (c (k6Verts 5)).isLt
  omega

/-! ## Section 4: Explicit 3-Vertex Cut Disconnecting `graphG` (`κ(graphG) ≤ 3`) -/

/-- Explicit 3-vertex separator disconnecting the outer copy (`Sum.inl`) from the inner copy (`Sum.inr`). -/
def cut3 : List V48 := [Sum.inl 0, Sum.inl 1, Sum.inl 2]

theorem cut3_length : cut3.length = 3 := rfl

/-- Partition predicate: true on `Sum.inl u` (`u ∉ {0,1,2}`), false on `Sum.inr v`. -/
def isOuterSide : V48 → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- No edge of `graphG` crosses from `isOuterSide = true` (outside `cut3`) to `isOuterSide = false`. -/
theorem no_edge_crosses_cut3 :
    ∀ x y : V48, x ∉ cut3 → adjG x y = true → isOuterSide x = true → isOuterSide y = true := by
  intro x y hx hadj hout
  cases x with
  | inr _ => simp [isOuterSide] at hout
  | inl u =>
    cases y with
    | inl _ => rfl
    | inr v =>
      simp only [adjG, Bool.and_eq_true] at hadj
      have hu : u.val < 3 := of_decide_eq_true hadj.1
      have hmem : Sum.inl u ∈ cut3 := by
        unfold cut3
        rcases u with ⟨uval, hlt⟩
        dsimp only at hu
        match uval with
        | 0 => exact List.Mem.head _
        | 1 => exact List.Mem.tail _ (List.Mem.head _)
        | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | k + 3 => exact False.elim (by clear hx hadj hout; omega)
      exact absurd hmem hx

/-- Every walk in `graphG \ cut3` starting on the outer side stays on the outer side. -/
theorem walk_stays_outer_after_cut3 {x y : V48} (hw : WalkAvoids adjG cut3 x y)
    (hx : isOuterSide x = true) : isOuterSide y = true := by
  induction hw with
  | refl _ _ => exact hx
  | step hu hadj _ ih => exact ih (no_edge_crosses_cut3 _ _ hu hadj hx)

/-- **Theorem M2 (Explicit 3-Vertex Cut Separates `Sum.inl 6` from `Sum.inr 6`).** -/
theorem graphG_cut3_separates_inl6_inr6 : ¬ WalkAvoids adjG cut3 (Sum.inl 6) (Sum.inr 6) := by
  intro hw
  have h := walk_stays_outer_after_cut3 hw rfl
  simp [isOuterSide] at h

/-- **Theorem M3 (`Mo474314Disproof.graphG` is NOT 4-Connected).** -/
theorem graphG_not_four_connected : ¬ VertexConnected adjG 4 := by
  intro hconn
  have h1 : Sum.inl 6 ∉ cut3 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  have h2 : Sum.inr 6 ∉ cut3 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  exact graphG_cut3_separates_inl6_inr6 (hconn cut3 (by decide) (Sum.inl 6) (Sum.inr 6) h1 h2)

/-- **Theorem M4 (`Mo474314Disproof.graphG` is NOT 7-Connected).**
Directly establishes that `proofs/mo-474314.lean` (Zenodo `10.5281/zenodo.24770135`) fails the
7-vertex-connectivity hypothesis of MathOverflow 474314. -/
theorem graphG_not_seven_connected : ¬ VertexConnected adjG 7 := by
  intro hconn
  have h1 : Sum.inl 6 ∉ cut3 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  have h2 : Sum.inr 6 ∉ cut3 := fun h => Bool.noConfusion ((memBool_eq_true_iff _ _).mpr h)
  exact graphG_cut3_separates_inl6_inr6 (hconn cut3 (by decide) (Sum.inl 6) (Sum.inr 6) h1 h2)

/-! ## Section 5: Exact Lower Bound `ThreeConnected graphG` (Hence `κ(graphG) = 3` Exactly!) -/

def filterInl (S : List V48) : List (Fin 24) :=
  S.filterMap fun
    | Sum.inl u => some u
    | Sum.inr _ => none

def filterInr (S : List V48) : List (Fin 24) :=
  S.filterMap fun
    | Sum.inl _ => none
    | Sum.inr u => some u

theorem filterInl_length_le (S : List V48) : (filterInl S).length ≤ S.length := by
  induction S with
  | nil => simp [filterInl]
  | cons x xs ih =>
    cases x with
    | inl u =>
      change (u :: filterInl xs).length ≤ (Sum.inl u :: xs).length
      simp only [List.length_cons]
      omega
    | inr u =>
      change (filterInl xs).length ≤ (Sum.inr u :: xs).length
      simp only [List.length_cons]
      omega

theorem filterInr_length_le (S : List V48) : (filterInr S).length ≤ S.length := by
  induction S with
  | nil => simp [filterInr]
  | cons x xs ih =>
    cases x with
    | inl u =>
      change (filterInr xs).length ≤ (Sum.inl u :: xs).length
      simp only [List.length_cons]
      omega
    | inr u =>
      change (u :: filterInr xs).length ≤ (Sum.inr u :: xs).length
      simp only [List.length_cons]
      omega

theorem not_mem_filterInl {S : List V48} {u : Fin 24} (h : Sum.inl u ∉ S) : u ∉ filterInl S := by
  intro hm
  unfold filterInl at hm
  obtain ⟨x, hxS, hfx⟩ := List.mem_filterMap.mp hm
  cases x with
  | inl w =>
    simp only [Option.some.injEq] at hfx
    subst hfx
    exact h hxS
  | inr _ => simp at hfx

theorem not_mem_filterInr {S : List V48} {u : Fin 24} (h : Sum.inr u ∉ S) : u ∉ filterInr S := by
  intro hm
  unfold filterInr at hm
  obtain ⟨x, hxS, hfx⟩ := List.mem_filterMap.mp hm
  cases x with
  | inl _ => simp at hfx
  | inr w =>
    simp only [Option.some.injEq] at hfx
    subst hfx
    exact h hxS

theorem liftWalk_inl {S : List V48} {u v : Fin 24}
    (hw : WalkAvoids adjR (filterInl S) u v) : WalkAvoids adjG S (Sum.inl u) (Sum.inl v) := by
  induction hw with
  | refl a ha =>
    exact WalkAvoids.refl (Sum.inl a) (fun hmem => ha (List.mem_filterMap.mpr ⟨Sum.inl a, hmem, rfl⟩))
  | @step a w b ha hadj _ ih =>
    exact @WalkAvoids.step _ adjG S (Sum.inl a) (Sum.inl w) (Sum.inl b)
      (fun hmem => ha (List.mem_filterMap.mpr ⟨Sum.inl a, hmem, rfl⟩)) hadj ih

theorem liftWalk_inr {S : List V48} {u v : Fin 24}
    (hw : WalkAvoids adjR (filterInr S) u v) : WalkAvoids adjG S (Sum.inr u) (Sum.inr v) := by
  induction hw with
  | refl a ha =>
    exact WalkAvoids.refl (Sum.inr a) (fun hmem => ha (List.mem_filterMap.mpr ⟨Sum.inr a, hmem, rfl⟩))
  | @step a w b ha hadj _ ih =>
    exact @WalkAvoids.step _ adjG S (Sum.inr a) (Sum.inr w) (Sum.inr b)
      (fun hmem => ha (List.mem_filterMap.mpr ⟨Sum.inr a, hmem, rfl⟩)) hadj ih

/-- When `S.length < 3`, at least one of the 3 vertex-disjoint bridge edges
`(inl 0, inr 3)`, `(inl 1, inr 4)`, `(inl 2, inr 5)` avoids `S`. -/
theorem exists_intact_bridge (S : List V48) (hS : S.length < 3) :
    ∃ a b : Fin 24, adjG (Sum.inl a) (Sum.inr b) = true ∧ Sum.inl a ∉ S ∧ Sum.inr b ∉ S := by
  let buckets : List (List V48) :=
    [[Sum.inl 0, Sum.inr 3], [Sum.inl 1, Sum.inr 4], [Sum.inl 2, Sum.inr 5]]
  have hnodup : buckets.flatten.Nodup := nodup_of_nodupBool _ (by decide)
  obtain ⟨bk, hbk, hdisj⟩ := exists_disjoint_bucket buckets S hnodup hS
  simp only [buckets, List.mem_cons, List.not_mem_nil, or_false] at hbk
  rcases hbk with rfl | rfl | rfl
  · exact ⟨0, 3, by decide, hdisj _ (by simp), hdisj _ (by simp)⟩
  · exact ⟨1, 4, by decide, hdisj _ (by simp), hdisj _ (by simp)⟩
  · exact ⟨2, 5, by decide, hdisj _ (by simp), hdisj _ (by simp)⟩

/-- **Theorem M5 (`graphG` is 3-Vertex-Connected, so Exact Connectivity `κ(graphG) = 3`).** -/
theorem graphG_three_connected : VertexConnected adjG 3 := by
  intro S hS x y hx hy
  have hL : (filterInl S).length < 7 := by have := filterInl_length_le S; omega
  have hR : (filterInr S).length < 7 := by have := filterInr_length_le S; omega
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact liftWalk_inl (graphR_seven_connected (filterInl S) hL u v
        (not_mem_filterInl hx) (not_mem_filterInl hy))
    | inr v =>
      obtain ⟨a, b, hab, haS, hbS⟩ := exists_intact_bridge S hS
      have w1 := liftWalk_inl (graphR_seven_connected (filterInl S) hL u a
        (not_mem_filterInl hx) (not_mem_filterInl haS))
      have w2 := WalkAvoids.step haS hab (WalkAvoids.refl (Sum.inr b) hbS)
      have w3 := liftWalk_inr (graphR_seven_connected (filterInr S) hR b v
        (not_mem_filterInr hbS) (not_mem_filterInr hy))
      exact walkAvoids_trans w1 (walkAvoids_trans w2 w3)
  | inr u =>
    cases y with
    | inr v =>
      exact liftWalk_inr (graphR_seven_connected (filterInr S) hR u v
        (not_mem_filterInr hx) (not_mem_filterInr hy))
    | inl v =>
      obtain ⟨a, b, hab, haS, hbS⟩ := exists_intact_bridge S hS
      have w1 := liftWalk_inr (graphR_seven_connected (filterInr S) hR u b
        (not_mem_filterInr hx) (not_mem_filterInr hbS))
      have hba : adjG (Sum.inr b) (Sum.inl a) = true := by rw [adjG_symm]; exact hab
      have w2 := WalkAvoids.step hbS hba (WalkAvoids.refl (Sum.inl a) haS)
      have w3 := liftWalk_inl (graphR_seven_connected (filterInl S) hL a v
        (not_mem_filterInl haS) (not_mem_filterInl hy))
      exact walkAvoids_trans w1 (walkAvoids_trans w2 w3)

/-- **Master Part I Graph Erratum Summary (`mo-474314` / Zenodo `10.5281/zenodo.24770135`).** -/
theorem mo474314_complete_connectivity_refutation :
    (VertexConnected adjR 7 ∧ ¬ VertexConnected adjR 8 ∧ ValidColoring adjR 4 colorR) ∧
    (VertexConnected adjG 3 ∧ ¬ VertexConnected adjG 4 ∧ ¬ VertexConnected adjG 7 ∧
      (∀ x : V48, 7 ≤ degG x) ∧ degG (Sum.inl 6) = 7 ∧
      ¬ ∃ c : V48 → Fin 5, ValidColoring adjG 5 c) :=
  ⟨⟨graphR_seven_connected, graphR_not_eight_connected, graphR_four_colorable⟩,
   ⟨graphG_three_connected, graphG_not_four_connected, graphG_not_seven_connected,
    graphG_min_degree_ge_7, graphG_deg_inl6_eq_7, graphG_not_five_colorable⟩⟩

end

end LtsFrontier.Mo474314Refutation

