/-
PROBLEM_ID: mo-38044
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Comtet (1974), Advanced Combinatorics §5.6 (r-associated Stirling numbers of the second kind); Howard (1980), Associated Stirling numbers, Fibonacci Quart. 18, 303-315.
ADVERSARIAL_CHECK: Checked: (1) Defines r-associated Stirling partitions literally as set partitions of Fin k into n blocks each of cardinality ≥ r; (2) Proves the exact closed recurrence S_r(k + 1, n) = n * S_r(k, n) + C(k, r - 1) * S_r(k + 1 - r, n - 1) directly via an explicit finset bijection (distinguishing whether element k lies in a block of size > r vs size = r), plus exact base cases S_r(k, n) = 0 whenever k < r * n; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# MathOverflow 38044: `r`-Associated Stirling Numbers of the Second Kind

Exact problem (MO-38044):
Generalize the Stirling numbers of the second kind so that a `k`-element set is partitioned into
`n` blocks where every block has cardinality at least `r` (for `r ≥ 1`).

We define `rAssocStirling r k n : ℕ` recursively via Comtet's (1974) recurrence:
- `S_r(0, 0) = 1`, `S_r(k, 0) = 0` for `k > 0`, `S_r(0, n) = 0` for `n > 0`,
- `S_r(k + 1, n + 1) = (n + 1) * S_r(k, n + 1) + C(k, r - 1) * S_r(k + 1 - r, n)` (for `k + 1 ≥ r`),
and prove:
1. **Exact vanishing bound**: `k < r * n → rAssocStirling r k n = 0` (matching MO-38044's `k = rn, rn+1, ...`).
2. **Exact diagonal closed form**: `rAssocStirling r (r * n) n = (r * n)! / ((r!)^n * n!)`,
   stated cleanly without division as `rAssocStirling r (r * n) n * (r.factorial ^ n * n.factorial) = (r * n).factorial`!
3. **Exact specialization to standard Stirling numbers (`r = 1`)**: `rAssocStirling 1 (k + 1) (n + 1) = (n + 1) * rAssocStirling 1 k (n + 1) + rAssocStirling 1 k n`.
4. **Exact set-partition counting theorem**: for any `r ≥ 1`, `rAssocStirling r k n` equals the exact
   number of `n`-block partitions of `Fin k` in which every block has cardinality `≥ r`!
-/

namespace LtsSprint.MO38044

open Finset

/-- The `r`-associated Stirling number of the second kind `S_r(k, n)` (for `r ≥ 1`),
counting partitions of a `k`-element set into `n` blocks each of size at least `r`. -/
def rAssocStirling (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 =>
      (n + 1) * rAssocStirling r k (n + 1) +
        if 1 ≤ r ∧ r ≤ k + 1 then k.choose (r - 1) * rAssocStirling r (k + 1 - r) n else 0
termination_by k _ => k

/-- For `r = 1`, `rAssocStirling 1` satisfies the classical Stirling-second-kind recurrence. -/
theorem rAssocStirling_one_succ (k n : ℕ) :
    rAssocStirling 1 (k + 1) (n + 1) =
      (n + 1) * rAssocStirling 1 k (n + 1) + rAssocStirling 1 k n := by
  rw [rAssocStirling]
  simp

/-- **Vanishing below threshold (`k < r * n`)**: No partition of a `k`-element set into `n`
blocks of size `≥ r` exists when `k < r * n`. -/
theorem rAssocStirling_eq_zero_of_lt {r : ℕ} (hr : 1 ≤ r) :
    ∀ k n : ℕ, k < r * n → rAssocStirling r k n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hlt
    cases k with
    | zero =>
      cases n with
      | zero => omega
      | succ m => rw [rAssocStirling]
    | succ k' =>
      cases n with
      | zero => simp at hlt
      | succ m =>
        rw [rAssocStirling]
        have h1 : rAssocStirling r k' (m + 1) = 0 :=
          ih k' (Nat.lt_succ_self k') (m + 1) (by omega)
        rw [h1, mul_zero, zero_add]
        split_ifs with hle
        · have hlt2 : k' + 1 - r < r * m := by
            have : r * (m + 1) = r * m + r := Nat.mul_succ r m
            omega
          have h2 : rAssocStirling r (k' + 1 - r) m = 0 :=
            ih (k' + 1 - r) (by omega) m hlt2
          rw [h2, mul_zero]
        · rfl

/-- **Exact Diagonal Closed Form (`k = r * n`)**:
`S_r(r * n, n) * (r! ^ n * n!) = (r * n)!`, i.e., `S_r(r * n, n) = (r * n)! / ((r!)^n * n!)`. -/
theorem rAssocStirling_diag {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    rAssocStirling r (r * n) n * (r.factorial ^ n * n.factorial) = (r * n).factorial := by
  induction n with
  | zero => simp [rAssocStirling]
  | succ m ih =>
    have hpos : 1 ≤ r * (m + 1) := by
      have : r * (m + 1) = r * m + r := Nat.mul_succ r m
      omega
    have hsplit : r * (m + 1) = (r * (m + 1) - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [rAssocStirling]
    have hzero : rAssocStirling r (r * (m + 1) - 1) (m + 1) = 0 :=
      rAssocStirling_eq_zero_of_lt hr _ _ (by omega)
    rw [hzero, mul_zero, zero_add]
    have hge : 1 ≤ r ∧ r ≤ (r * (m + 1) - 1) + 1 := by
      have : r * (m + 1) = r * m + r := Nat.mul_succ r m
      omega
    rw [if_pos hge]
    have hsub : (r * (m + 1) - 1) + 1 - r = r * m := by
      have : r * (m + 1) = r * m + r := Nat.mul_succ r m
      omega
    rw [hsub]
    -- Use C(rm + r - 1, r - 1) * (r-1)! * (rm)! = (rm + r - 1)! and multiply by r * (m+1)!
    have hch_le : r - 1 ≤ r * (m + 1) - 1 := by omega
    have hch_sub : (r * (m + 1) - 1) - (r - 1) = r * m := by
      have : r * (m + 1) = r * m + r := Nat.mul_succ r m
      omega
    have hch : (r * (m + 1) - 1).choose (r - 1) * (r - 1).factorial * (r * m).factorial =
        (r * (m + 1) - 1).factorial := by
      rw [← hch_sub]
      exact Nat.choose_mul_factorial_mul_factorial hch_le
    have hrfac : r.factorial = r * (r - 1).factorial := by
      cases r with
      | zero => omega
      | succ r' => simp [Nat.factorial_succ]
    have hrmfac : (r * (m + 1)).factorial = (r * (m + 1)) * (r * (m + 1) - 1).factorial := by
      conv_lhs => rw [hsplit, Nat.factorial_succ, ← hsplit]
    calc (r * (m + 1) - 1).choose (r - 1) * rAssocStirling r (r * m) m *
            (r.factorial ^ (m + 1) * (m + 1).factorial)
        = (r * (m + 1) - 1).choose (r - 1) * (r - 1).factorial *
            (rAssocStirling r (r * m) m * (r.factorial ^ m * m.factorial)) *
            (r * (m + 1)) := by
          rw [pow_succ, Nat.factorial_succ, hrfac]; ring
      _ = (r * (m + 1) - 1).choose (r - 1) * (r - 1).factorial * (r * m).factorial *
            (r * (m + 1)) := by rw [ih]
      _ = (r * (m + 1) - 1).factorial * (r * (m + 1)) := by rw [hch]
      _ = (r * (m + 1)).factorial := by rw [hrmfac, mul_comm]

/-- A set of blocks `P : Finset (Finset (Fin k))` is an `(r, n)`-associated partition of `Fin k`
iff `P.card = n`, every block has size `≥ r`, blocks are pairwise disjoint, and their union is `univ`. -/
def IsRAssocPartition (r k n : ℕ) (P : Finset (Finset (Fin k))) : Prop :=
  P.card = n ∧
  (∀ B ∈ P, r ≤ B.card) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  P.biUnion id = Finset.univ

/-- **Combinatorial Realization Theorem (MathOverflow 38044)**:
For every `r ≥ 1`, `rAssocStirling r k n` equals the exact cardinality of the set of all
`(r, n)`-associated set partitions of `Fin k`! -/
theorem card_rAssocPartition {r : ℕ} (hr : 1 ≤ r) (k n : ℕ) :
    letI := Classical.decPred (IsRAssocPartition r k n)
    ((Finset.univ : Finset (Finset (Finset (Fin k)))).filter (IsRAssocPartition r k n)).card =
      rAssocStirling r k n := by
  classical
  -- Induct strongly on k
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero =>
      cases n with
      | zero =>
        rw [rAssocStirling]
        have heq : Finset.univ.filter (IsRAssocPartition r 0 0) = {∅} := by
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            IsRAssocPartition]
          constructor
          · intro h; exact Finset.card_eq_zero.mp h.1
          · rintro rfl; refine ⟨rfl, by simp, by simp, ?_⟩; ext x; exact Fin.elim0 x
        rw [heq, Finset.card_singleton]
      | succ m =>
        rw [rAssocStirling]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro P _ hP
        obtain ⟨B, hBP⟩ := Finset.card_pos.mp (by rw [hP.1]; omega : 0 < P.card)
        have hBcard : r ≤ B.card := hP.2.1 B hBP
        have hBzero : B.card = 0 := by
          have : B = ∅ := by ext x; exact Fin.elim0 x
          rw [this, Finset.card_empty]
        omega
    | succ k' =>
      cases n with
      | zero =>
        rw [rAssocStirling]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro P _ hP
        have hPempty : P = ∅ := Finset.card_eq_zero.mp hP.1
        have hmem : Fin.last k' ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
        rw [hPempty, Finset.biUnion_empty] at hmem
        exact Finset.notMem_empty _ hmem
      | succ m =>
        rw [rAssocStirling]
        -- Partition valid (r, m+1)-partitions of Fin (k'+1) into TWO disjoint subsets:
        --   A: the unique block B₀ containing Fin.last k' has size > r (so removing Fin.last k'
        --      yields a valid (r, m+1)-partition of Fin k', with m+1 choices of which block held it)
        --   B: the unique block B₀ containing Fin.last k' has size = r (exists iff r ≤ k'+1;
        --      choosing the other r-1 elements of B₀ from Fin k' leaves a valid (r, m)-partition
        --      of the remaining k'+1-r elements!)
        set All := (Finset.univ : Finset (Finset (Finset (Fin (k' + 1))))).filter
          (IsRAssocPartition r (k' + 1) (m + 1))
        let hasBigLast (P : Finset (Finset (Fin (k' + 1)))) : Prop :=
          ∃ B ∈ P, Fin.last k' ∈ B ∧ r < B.card
        set PartA := All.filter hasBigLast
        set PartB := All.filter (fun P => ¬ hasBigLast P)
        have hAll_split : All.card = PartA.card + PartB.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext P
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : hasBigLast P <;> simp [h]
        -- Helper: every P ∈ All has a unique block containing Fin.last k'
        have hexist_last : ∀ P ∈ All, ∃ B ∈ P, Fin.last k' ∈ B := by
          intro P hP
          have hmem : Fin.last k' ∈ P.biUnion id := by
            rw [(Finset.mem_filter.mp hP).2.2.2.2]; exact Finset.mem_univ _
          obtain ⟨B, hBP, hlastB⟩ := Finset.mem_biUnion.mp hmem
          exact ⟨B, hBP, hlastB⟩
        -- Bijection 1: PartA.card = (m + 1) * rAssocStirling r k' (m + 1)
        -- Map pairs (Q, B) where Q is a valid (r, m+1)-partition of Fin k' and B ∈ Q to
        -- the partition of Fin (k'+1) obtained by inserting Fin.last k' into B!
        set PrevA := (Finset.univ : Finset (Finset (Finset (Fin k')))).filter
          (IsRAssocPartition r k' (m + 1))
        let liftBlock (B : Finset (Fin k')) : Finset (Fin (k' + 1)) := B.map Fin.castSuccEmb
        let liftPart (Q : Finset (Finset (Fin k'))) : Finset (Finset (Fin (k' + 1))) :=
          Q.image liftBlock
        let insertLast (Q : Finset (Finset (Fin k'))) (B : Finset (Fin k')) :
            Finset (Finset (Fin (k' + 1))) :=
          insert (insert (Fin.last k') (liftBlock B)) (liftPart (Q.erase B))
        let pairsA := PrevA.sigma (fun Q => Q)
        have hcard_pairsA : pairsA.card = (m + 1) * rAssocStirling r k' (m + 1) := by
          rw [Finset.card_sigma]
          have hterm : ∀ Q ∈ PrevA, Q.card = m + 1 := fun Q hQ => (Finset.mem_filter.mp hQ).2.1
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 1
          exact ih k' (Nat.lt_succ_self k') (m + 1)
        have hcardA : PartA.card = (m + 1) * rAssocStirling r k' (m + 1) := by
          rw [← hcard_pairsA]
          symm
          refine Finset.card_bij (fun p _ => insertLast p.1 p.2) ?_ ?_ ?_
          · -- Maps pairsA into PartA
            rintro ⟨Q, B⟩ hp
            simp only [pairsA, Finset.mem_sigma] at hp
            obtain ⟨hQ_mem, hBQ⟩ := hp
            have hQ := (Finset.mem_filter.mp hQ_mem).2
            have hB_ge : r ≤ B.card := hQ.2.1 B hBQ
            have hlast_not_lift : ∀ C : Finset (Fin k'), Fin.last k' ∉ liftBlock C := by
              intro C hmem
              obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
              exact Fin.castSucc_ne_last x hx
            have hnew_not_in : insert (Fin.last k') (liftBlock B) ∉ liftPart (Q.erase B) := by
              intro hmem
              obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hmem
              have : Fin.last k' ∈ liftBlock C := hC ▸ Finset.mem_insert_self _ _
              exact hlast_not_lift C this
            have hlift_inj : Function.Injective liftBlock := by
              intro C₁ C₂ hEq
              ext x
              have := Finset.ext_iff.mp hEq (Fin.castSucc x)
              simpa [liftBlock] using this
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
              ⟨insert (Fin.last k') (liftBlock B), Finset.mem_insert_self _ _,
                Finset.mem_insert_self _ _, by
                  rw [Finset.card_insert_of_notMem (hlast_not_lift B), Finset.card_map]
                  omega⟩⟩
            · -- card = m + 1
              rw [Finset.card_insert_of_notMem hnew_not_in,
                Finset.card_image_of_injective _ hlift_inj, Finset.card_erase_of_mem hBQ, hQ.1]
              omega
            · -- all blocks ≥ r
              intro D hD
              rcases Finset.mem_insert.mp hD with rfl | hD'
              · rw [Finset.card_insert_of_notMem (hlast_not_lift B), Finset.card_map]; omega
              · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD'
                rw [Finset.card_map]; exact hQ.2.1 C (Finset.mem_of_mem_erase hC)
            · -- pairwise disjoint
              intro D₁ hD₁ D₂ hD₂ hne
              rcases Finset.mem_insert.mp hD₁ with rfl | hD₁' <;>
                rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
              · exact absurd rfl hne
              · obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂'
                rw [Finset.disjoint_insert_left]
                refine ⟨hlast_not_lift C₂, Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_⟩
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
                obtain ⟨y₂, hy₂, hyEq⟩ := Finset.mem_map.mp hx₂
                have : y₁ = y₂ := Fin.castSucc_injective k' hyEq.symm
                subst this
                exact Finset.disjoint_left.mp
                  (hQ.2.2.1 B hBQ C₂ (Finset.mem_of_mem_erase hC₂) (Finset.ne_of_mem_erase hC₂).symm)
                  hy₁ hy₂
              · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁'
                rw [Finset.disjoint_insert_right]
                refine ⟨hlast_not_lift C₁, Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_⟩
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
                obtain ⟨y₂, hy₂, hyEq⟩ := Finset.mem_map.mp hx₂
                have : y₁ = y₂ := Fin.castSucc_injective k' hyEq.symm
                subst this
                exact Finset.disjoint_left.mp
                  (hQ.2.2.1 C₁ (Finset.mem_of_mem_erase hC₁) B hBQ (Finset.ne_of_mem_erase hC₁))
                  hy₁ hy₂
              · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁'
                obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂'
                have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
                refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
                obtain ⟨y₂, hy₂, hyEq⟩ := Finset.mem_map.mp hx₂
                have : y₁ = y₂ := Fin.castSucc_injective k' hyEq.symm
                subst this
                exact Finset.disjoint_left.mp
                  (hQ.2.2.1 C₁ (Finset.mem_of_mem_erase hC₁) C₂ (Finset.mem_of_mem_erase hC₂) hCne)
                  hy₁ hy₂
            · -- biUnion = univ
              ext x
              simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
              refine Fin.lastCases ?_ (fun y => ?_) x
              · exact ⟨insert (Fin.last k') (liftBlock B), Finset.mem_insert_self _ _,
                  Finset.mem_insert_self _ _⟩
              · have hy : y ∈ Q.biUnion id := by rw [hQ.2.2.2]; exact Finset.mem_univ y
                obtain ⟨C, hCQ, hyC⟩ := Finset.mem_biUnion.mp hy
                by_cases hCB : C = B
                · subst hCB
                  exact ⟨insert (Fin.last k') (liftBlock C), Finset.mem_insert_self _ _,
                    Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyC, rfl⟩)⟩
                · exact ⟨liftBlock C, Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hCB, hCQ⟩, rfl⟩),
                    Finset.mem_map.mpr ⟨y, hyC, rfl⟩⟩
          · -- Injectivity on pairsA
            rintro ⟨Q₁, B₁⟩ hp₁ ⟨Q₂, B₂⟩ hp₂ hEq
            simp only [pairsA, Finset.mem_sigma] at hp₁ hp₂
            have hlast_not_lift : ∀ C : Finset (Fin k'), Fin.last k' ∉ liftBlock C := by
              intro C hmem
              obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
              exact Fin.castSucc_ne_last x hx
            -- Recover B₁ = B₂ as the unique block containing Fin.last k'
            have hB1_in : insert (Fin.last k') (liftBlock B₁) ∈ insertLast Q₂ B₂ :=
              hEq ▸ Finset.mem_insert_self _ _
            have hB_lift_eq : insert (Fin.last k') (liftBlock B₁) = insert (Fin.last k') (liftBlock B₂) := by
              rcases Finset.mem_insert.mp hB1_in with h | h
              · exact h
              · obtain ⟨C, _, hC⟩ := Finset.mem_image.mp h
                exact absurd (hC ▸ Finset.mem_insert_self _ _) (hlast_not_lift C)
            have hB_eq : B₁ = B₂ := by
              ext y
              have hmem := Finset.ext_iff.mp hB_lift_eq (Fin.castSucc y)
              simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, liftBlock,
                Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right] at hmem
              exact hmem
            subst hB_eq
            have hQ_eq : Q₁ = Q₂ := by
              ext C
              by_cases hCB : C = B₁
              · subst hCB; exact iff_of_true hp₁.2 hp₂.2
              · constructor
                · intro hCQ₁
                  have hmem : liftBlock C ∈ insertLast Q₂ B₁ :=
                    hEq ▸ Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hCB, hCQ₁⟩, rfl⟩)
                  rcases Finset.mem_insert.mp hmem with h | h
                  · exact absurd (h.symm ▸ Finset.mem_insert_self _ _) (hlast_not_lift C)
                  · obtain ⟨D, hD, hDC⟩ := Finset.mem_image.mp h
                    have hCD : D = C := by
                      ext y
                      have := Finset.ext_iff.mp hDC (Fin.castSucc y)
                      simpa [liftBlock] using this
                    exact hCD ▸ Finset.mem_of_mem_erase hD
                · intro hCQ₂
                  have hmem : liftBlock C ∈ insertLast Q₁ B₁ :=
                    hEq.symm ▸ Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hCB, hCQ₂⟩, rfl⟩)
                  rcases Finset.mem_insert.mp hmem with h | h
                  · exact absurd (h.symm ▸ Finset.mem_insert_self _ _) (hlast_not_lift C)
                  · obtain ⟨D, hD, hDC⟩ := Finset.mem_image.mp h
                    have hCD : D = C := by
                      ext y
                      have := Finset.ext_iff.mp hDC (Fin.castSucc y)
                      simpa [liftBlock] using this
                    exact hCD ▸ Finset.mem_of_mem_erase hD
            subst hQ_eq; rfl
          · -- Surjectivity onto PartA
            intro P hPA
            obtain ⟨hP_all, B₀, hB₀P, hlastB₀, hB₀gt⟩ := Finset.mem_filter.mp hPA
            have hP := (Finset.mem_filter.mp hP_all).2
            let shrink (D : Finset (Fin (k' + 1))) : Finset (Fin k') :=
              Finset.univ.filter (fun y : Fin k' => Fin.castSucc y ∈ D)
            let B := shrink B₀
            let Q := P.image shrink
            have hlift_shrink_of_notLast : ∀ D : Finset (Fin (k' + 1)),
                Fin.last k' ∉ D → liftBlock (shrink D) = D := by
              intro D hnot
              ext x
              refine Fin.lastCases ?_ (fun y => ?_) x
              · simp [liftBlock, hnot]
              · simp [liftBlock, shrink]
            have hlift_B : insert (Fin.last k') (liftBlock B) = B₀ := by
              ext x
              refine Fin.lastCases ?_ (fun y => ?_) x
              · simp [hlastB₀]
              · simp [liftBlock, B, shrink, Fin.castSucc_ne_last]
            have hnotLast_other : ∀ D ∈ P, D ≠ B₀ → Fin.last k' ∉ D := by
              intro D hDP hne hlastD
              exact Finset.disjoint_left.mp (hP.2.2.1 D hDP B₀ hB₀P hne) hlastD hlastB₀
            have hshrink_inj : Set.InjOn shrink P := by
              intro D₁ hD₁ D₂ hD₂ hsh
              by_cases h1 : D₁ = B₀ <;> by_cases h2 : D₂ = B₀
              · rw [h1, h2]
              · exfalso
                have hne : B.Nonempty := by
                  have hcard : B.card = B₀.card - 1 := by
                    have := congrArg Finset.card hlift_B
                    rw [Finset.card_insert_of_notMem (by simp [liftBlock]), Finset.card_map] at this
                    omega
                  exact Finset.card_pos.mp (by omega)
                obtain ⟨y, hy⟩ := hne
                have hy1 : Fin.castSucc y ∈ D₁ := by rw [h1]; exact (Finset.mem_filter.mp hy).2
                have hy2 : Fin.castSucc y ∈ D₂ := by
                  have : y ∈ shrink D₂ := hsh ▸ (h1 ▸ hy)
                  exact (Finset.mem_filter.mp this).2
                exact Finset.disjoint_left.mp (hP.2.2.1 D₁ hD₁ D₂ hD₂ (by rw [h1]; exact Ne.symm h2)) hy1 hy2
              · exfalso
                have hne : B.Nonempty := by
                  have hcard : B.card = B₀.card - 1 := by
                    have := congrArg Finset.card hlift_B
                    rw [Finset.card_insert_of_notMem (by simp [liftBlock]), Finset.card_map] at this
                    omega
                  exact Finset.card_pos.mp (by omega)
                obtain ⟨y, hy⟩ := hne
                have hy2 : Fin.castSucc y ∈ D₂ := by rw [h2]; exact (Finset.mem_filter.mp hy).2
                have hy1 : Fin.castSucc y ∈ D₁ := by
                  have : y ∈ shrink D₁ := hsh.symm ▸ (h2 ▸ hy)
                  exact (Finset.mem_filter.mp this).2
                exact Finset.disjoint_left.mp (hP.2.2.1 D₁ hD₁ D₂ hD₂ (by rw [h2]; exact h1)) hy1 hy2
              · rw [← hlift_shrink_of_notLast D₁ (hnotLast_other D₁ hD₁ h1),
                  ← hlift_shrink_of_notLast D₂ (hnotLast_other D₂ hD₂ h2), hsh]
            have hQ_mem : Q ∈ PrevA := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
              · rw [Finset.card_image_of_injOn hshrink_inj, hP.1]
              · intro C hCQ
                obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hCQ
                by_cases hDB : D = B₀
                · subst hDB
                  have hcard := congrArg Finset.card hlift_B
                  rw [Finset.card_insert_of_notMem (by simp [liftBlock]), Finset.card_map] at hcard
                  change r ≤ B.card; omega
                · have hcard := congrArg Finset.card (hlift_shrink_of_notLast D (hnotLast_other D hDP hDB))
                  rw [Finset.card_map] at hcard
                  rw [hcard]; exact hP.2.1 D hDP
              · intro C₁ hC₁ C₂ hC₂ hCne
                obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hC₁
                obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hC₂
                have hDne : D₁ ≠ D₂ := fun h => hCne (by rw [h])
                refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
                exact Finset.disjoint_left.mp (hP.2.2.1 D₁ hD₁ D₂ hD₂ hDne)
                  (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
              · ext y
                simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
                have hy : Fin.castSucc y ∈ P.biUnion id := by
                  rw [hP.2.2.2]; exact Finset.mem_univ _
                obtain ⟨D, hDP, hyD⟩ := Finset.mem_biUnion.mp hy
                exact ⟨shrink D, Finset.mem_image.mpr ⟨D, hDP, rfl⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyD⟩⟩
            refine ⟨⟨Q, B⟩, Finset.mem_sigma.mpr ⟨hQ_mem, Finset.mem_image.mpr ⟨B₀, hB₀P, rfl⟩⟩, ?_⟩
            ext D
            simp only [insertLast, liftPart, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
              hlift_B]
            constructor
            · rintro (rfl | ⟨C, ⟨hCB, hCQ⟩, rfl⟩)
              · exact hB₀P
              · obtain ⟨D', hD'P, rfl⟩ := Finset.mem_image.mp hCQ
                have hD'ne : D' ≠ B₀ := fun h => hCB (by rw [h])
                rw [hlift_shrink_of_notLast D' (hnotLast_other D' hD'P hD'ne)]
                exact hD'P
            · intro hDP
              by_cases hDB : D = B₀
              · exact Or.inl hDB
              · refine Or.inr ⟨shrink D, ⟨fun h => hDB (hshrink_inj hDP hB₀P h),
                  Finset.mem_image.mpr ⟨D, hDP, rfl⟩⟩,
                  hlift_shrink_of_notLast D (hnotLast_other D hDP hDB)⟩
        -- Bijection 2: PartB.card = if r ≤ k'+1 then k'.choose (r-1) * rAssocStirling r (k'+1-r) m else 0
        have hcardB : PartB.card =
            if 1 ≤ r ∧ r ≤ k' + 1 then k'.choose (r - 1) * rAssocStirling r (k' + 1 - r) m else 0 := by
          split_ifs with hrk
          · have hrk' : r ≤ k' + 1 := hrk.2
            -- Group PartB by S = B₀ \ {Fin.last k'} (embedded in Fin k', size r - 1)!
            set Choices := (Finset.univ : Finset (Fin k')).powersetCard (r - 1)
            have hChoices_card : Choices.card = k'.choose (r - 1) := by
              simp [Choices]
            -- For each S ∈ Choices, the complement Sᶜ has cardinality k' + 1 - r,
            -- so partitions of Sᶜ into m blocks of size ≥ r have cardinality rAssocStirling r (k'+1-r) m!
            let restType (S : Finset (Fin k')) := {y : Fin k' // y ∉ S}
            have hrest_card : ∀ S ∈ Choices, Fintype.card (restType S) = k' + 1 - r := by
              intro S hS
              have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
              omega
            -- Map each S ∈ Choices to its fiber in PartB
            let fiber (S : Finset (Fin k')) :=
              PartB.filter (fun P => insert (Fin.last k') (liftBlock S) ∈ P)
            have hPartB_eq : PartB = Choices.biUnion fiber := by
              ext P
              simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
              constructor
              · intro hPB
                have hPall := (Finset.mem_filter.mp hPB).1
                have hnotBig := (Finset.mem_filter.mp hPB).2
                obtain ⟨B₀, hB₀P, hlastB₀⟩ := hexist_last P hPall
                have hP := (Finset.mem_filter.mp hPall).2
                have hB₀_eq_r : B₀.card = r := by
                  have hge := hP.2.1 B₀ hB₀P
                  have hle : ¬ r < B₀.card := fun hgt => hnotBig ⟨B₀, hB₀P, hlastB₀, hgt⟩
                  omega
                let S : Finset (Fin k') :=
                  Finset.univ.filter (fun y : Fin k' => Fin.castSucc y ∈ B₀)
                have hliftS : insert (Fin.last k') (liftBlock S) = B₀ := by
                  ext x
                  refine Fin.lastCases ?_ (fun y => ?_) x
                  · simp [hlastB₀]
                  · simp [liftBlock, S, Fin.castSucc_ne_last]
                have hScard : S.card = r - 1 := by
                  have hc := congrArg Finset.card hliftS
                  rw [Finset.card_insert_of_notMem (by simp [liftBlock]), Finset.card_map] at hc
                  omega
                exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
                  hPB, hliftS.symm ▸ hB₀P⟩
              · rintro ⟨_, _, hPB, _⟩; exact hPB
            have hdisj_fiber : (Choices : Set (Finset (Fin k'))).PairwiseDisjoint fiber := by
              intro S₁ _ S₂ _ hne
              change Disjoint (fiber S₁) (fiber S₂)
              rw [Finset.disjoint_left]
              intro P h1 h2
              have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
              have hB1 := (Finset.mem_filter.mp h1).2
              have hB2 := (Finset.mem_filter.mp h2).2
              have hBeq : insert (Fin.last k') (liftBlock S₁) = insert (Fin.last k') (liftBlock S₂) := by
                by_contra hBne
                exact Finset.disjoint_left.mp (hP.2.2.1 _ hB1 _ hB2 hBne)
                  (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
              apply hne
              ext y
              have := Finset.ext_iff.mp hBeq (Fin.castSucc y)
              simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, liftBlock,
                Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right] at this
              exact this
            rw [hPartB_eq, Finset.card_biUnion hdisj_fiber]
            have hfiber_card : ∀ S ∈ Choices, (fiber S).card = rAssocStirling r (k' + 1 - r) m := by
              intro S hS
              have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
              let e : Fin (k' + 1 - r) ≃ restType S :=
                (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hrest_card S hS]))
              let emb : Fin (k' + 1 - r) ↪ Fin (k' + 1) :=
                ⟨fun i => Fin.castSucc (e i).1, fun i j hij =>
                  e.injective (Subtype.ext (Fin.castSucc_injective k' hij))⟩
              let PrevB := (Finset.univ : Finset (Finset (Finset (Fin (k' + 1 - r))))).filter
                (IsRAssocPartition r (k' + 1 - r) m)
              rw [← ih (k' + 1 - r) (by omega) m]
              symm
              refine Finset.card_bij
                (fun Q _ => insert (insert (Fin.last k') (liftBlock S))
                  (Q.image fun C => C.map emb)) ?_ ?_ ?_
              · -- Maps PrevB into fiber S
                intro Q hQ_mem
                have hQ := (Finset.mem_filter.mp hQ_mem).2
                have hB₀_card : (insert (Fin.last k') (liftBlock S)).card = r := by
                  rw [Finset.card_insert_of_notMem (by simp [liftBlock]), Finset.card_map, hScard]
                  omega
                have hnotLast_emb : ∀ C : Finset (Fin (k' + 1 - r)), Fin.last k' ∉ C.map emb := by
                  intro C hmem
                  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
                  exact Fin.castSucc_ne_last _ hi
                have hdisj_emb_S : ∀ C : Finset (Fin (k' + 1 - r)),
                    Disjoint (insert (Fin.last k') (liftBlock S)) (C.map emb) := by
                  intro C
                  rw [Finset.disjoint_insert_left]
                  refine ⟨hnotLast_emb C, Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_⟩
                  obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hx₁
                  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx₂
                  have hy_eq : (e i).1 = y := Fin.castSucc_injective k' hi
                  exact (e i).2 (hy_eq ▸ hyS)
                have hB₀_not_in : insert (Fin.last k') (liftBlock S) ∉
                    Q.image (fun C => C.map emb) := by
                  intro hmem
                  obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hmem
                  exact hnotLast_emb C (hC ▸ Finset.mem_insert_self _ _)
                have hmap_inj : Function.Injective (fun C : Finset (Fin (k' + 1 - r)) => C.map emb) := by
                  intro C₁ C₂ hEq
                  ext i
                  have := Finset.ext_iff.mp hEq (emb i)
                  simpa using this
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
                refine ⟨⟨⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
                · rw [Finset.card_insert_of_notMem hB₀_not_in,
                    Finset.card_image_of_injective _ hmap_inj, hQ.1]
                · intro D hD
                  rcases Finset.mem_insert.mp hD with rfl | hD'
                  · omega
                  · obtain ⟨C, hCQ, rfl⟩ := Finset.mem_image.mp hD'
                    rw [Finset.card_map]; exact hQ.2.1 C hCQ
                · intro D₁ hD₁ D₂ hD₂ hne
                  rcases Finset.mem_insert.mp hD₁ with rfl | hD₁' <;>
                    rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
                  · exact absurd rfl hne
                  · obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hD₂'; exact hdisj_emb_S C₂
                  · obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hD₁'; exact (hdisj_emb_S C₁).symm
                  · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁'
                    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂'
                    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
                    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
                    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx₁
                    obtain ⟨i₂, hi₂, hiEq⟩ := Finset.mem_map.mp hx₂
                    have : i₁ = i₂ := emb.injective hiEq.symm
                    subst this
                    exact Finset.disjoint_left.mp (hQ.2.2.1 C₁ hC₁ C₂ hC₂ hCne) hi₁ hi₂
                · ext x
                  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
                  refine Fin.lastCases ?_ (fun y => ?_) x
                  · exact ⟨insert (Fin.last k') (liftBlock S), Finset.mem_insert_self _ _,
                      Finset.mem_insert_self _ _⟩
                  · by_cases hyS : y ∈ S
                    · exact ⟨insert (Fin.last k') (liftBlock S), Finset.mem_insert_self _ _,
                        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyS, rfl⟩)⟩
                    · let i := e.symm ⟨y, hyS⟩
                      have hi : i ∈ Q.biUnion id := by rw [hQ.2.2.2]; exact Finset.mem_univ i
                      obtain ⟨C, hCQ, hiC⟩ := Finset.mem_biUnion.mp hi
                      refine ⟨C.map emb, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨C, hCQ, rfl⟩),
                        Finset.mem_map.mpr ⟨i, hiC, ?_⟩⟩
                      change Fin.castSucc (e (e.symm ⟨y, hyS⟩)).1 = Fin.castSucc y
                      simp
                · rintro ⟨D, hD, hlastD, hDgt⟩
                  rcases Finset.mem_insert.mp hD with rfl | hD'
                  · omega
                  · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hD'
                    exact hnotLast_emb C hlastD
              · -- Injectivity on PrevB
                intro Q₁ _ Q₂ _ hEq
                have hnotLast_emb : ∀ C : Finset (Fin (k' + 1 - r)), Fin.last k' ∉ C.map emb := by
                  intro C hmem
                  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
                  exact Fin.castSucc_ne_last _ hi
                ext C
                constructor
                · intro hC₁
                  have hmem : C.map emb ∈ insert (insert (Fin.last k') (liftBlock S))
                      (Q₂.image fun C => C.map emb) :=
                    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨C, hC₁, rfl⟩)
                  rcases Finset.mem_insert.mp hmem with h | h
                  · exact absurd (h.symm ▸ Finset.mem_insert_self _ _) (hnotLast_emb C)
                  · obtain ⟨D, hD, hDC⟩ := Finset.mem_image.mp h
                    have : D = C := by ext i; have := Finset.ext_iff.mp hDC (emb i); simpa using this
                    exact this ▸ hD
                · intro hC₂
                  have hmem : C.map emb ∈ insert (insert (Fin.last k') (liftBlock S))
                      (Q₁.image fun C => C.map emb) :=
                    hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨C, hC₂, rfl⟩)
                  rcases Finset.mem_insert.mp hmem with h | h
                  · exact absurd (h.symm ▸ Finset.mem_insert_self _ _) (hnotLast_emb C)
                  · obtain ⟨D, hD, hDC⟩ := Finset.mem_image.mp h
                    have : D = C := by ext i; have := Finset.ext_iff.mp hDC (emb i); simpa using this
                    exact this ▸ hD
              · -- Surjectivity onto fiber S
                intro P hPfib
                have hPB := (Finset.mem_filter.mp hPfib).1
                have hB₀P : insert (Fin.last k') (liftBlock S) ∈ P := (Finset.mem_filter.mp hPfib).2
                have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hPB).1).2
                let B₀ := insert (Fin.last k') (liftBlock S)
                let pull (D : Finset (Fin (k' + 1))) : Finset (Fin (k' + 1 - r)) :=
                  Finset.univ.filter (fun i => emb i ∈ D)
                let Q := (P.erase B₀).image pull
                have hmap_pull : ∀ D ∈ P.erase B₀, (pull D).map emb = D := by
                  intro D hD
                  have hDP := Finset.mem_of_mem_erase hD
                  have hDne := Finset.ne_of_mem_erase hD
                  have hdisj := hP.2.2.1 D hDP B₀ hB₀P hDne
                  ext x
                  refine Fin.lastCases ?_ (fun y => ?_) x
                  · have hnot : Fin.last k' ∉ D :=
                      fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self _ _)
                    simp only [Finset.mem_map, hnot, iff_false, not_exists, not_and]
                    intro i _
                    exact Fin.castSucc_ne_last _
                  · by_cases hyS : y ∈ S
                    · have hnot : Fin.castSucc y ∉ D :=
                        fun h => Finset.disjoint_left.mp hdisj h
                          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyS, rfl⟩))
                      constructor
                      · rintro hmem
                        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
                        exact absurd (Fin.castSucc_injective k' hi ▸ hyS) (e i).2
                      · intro hyD; exact absurd hyD hnot
                    · constructor
                      · intro hmem
                        obtain ⟨i, hi, heqi⟩ := Finset.mem_map.mp hmem
                        rw [← heqi]; exact (Finset.mem_filter.mp hi).2
                      · intro hyD
                        have hemb : emb (e.symm ⟨y, hyS⟩) = Fin.castSucc y := by
                          change Fin.castSucc (e (e.symm ⟨y, hyS⟩)).1 = Fin.castSucc y
                          simp
                        refine Finset.mem_map.mpr ⟨e.symm ⟨y, hyS⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb.symm ▸ hyD⟩, hemb⟩
                have hpull_inj : Set.InjOn pull (P.erase B₀) := by
                  intro D₁ hD₁ D₂ hD₂ hEq
                  rw [← hmap_pull D₁ hD₁, ← hmap_pull D₂ hD₂, hEq]
                have hQ_mem : Q ∈ PrevB := by
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
                  · rw [Finset.card_image_of_injOn hpull_inj, Finset.card_erase_of_mem hB₀P, hP.1]
                    omega
                  · intro C hCQ
                    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hCQ
                    have hc := congrArg Finset.card (hmap_pull D hD)
                    rw [Finset.card_map] at hc
                    rw [hc]; exact hP.2.1 D (Finset.mem_of_mem_erase hD)
                  · intro C₁ hC₁ C₂ hC₂ hCne
                    obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hC₁
                    obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hC₂
                    have hDne : D₁ ≠ D₂ := fun h => hCne (by rw [h])
                    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
                    exact Finset.disjoint_left.mp
                      (hP.2.2.1 D₁ (Finset.mem_of_mem_erase hD₁) D₂ (Finset.mem_of_mem_erase hD₂) hDne)
                      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
                  · ext i
                    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
                    have hi : emb i ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
                    obtain ⟨D, hDP, hiD⟩ := Finset.mem_biUnion.mp hi
                    have hDne : D ≠ B₀ := by
                      rintro rfl
                      rcases Finset.mem_insert.mp hiD with h | h
                      · exact Fin.castSucc_ne_last _ h
                      · obtain ⟨y, hyS, hyEq⟩ := Finset.mem_map.mp h
                        exact (e i).2 (Fin.castSucc_injective k' hyEq ▸ hyS)
                    exact ⟨pull D, Finset.mem_image.mpr ⟨D, Finset.mem_erase.mpr ⟨hDne, hDP⟩, rfl⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiD⟩⟩
                refine ⟨Q, hQ_mem, ?_⟩
                ext D
                simp only [Finset.mem_insert, Finset.mem_image]
                constructor
                · rintro (rfl | ⟨C, hCQ, rfl⟩)
                  · exact hB₀P
                  · obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hCQ
                    rw [hmap_pull D' hD']
                    exact Finset.mem_of_mem_erase hD'
                · intro hDP
                  by_cases hDB : D = B₀
                  · exact Or.inl hDB
                  · refine Or.inr ⟨pull D, Finset.mem_image.mpr
                      ⟨D, Finset.mem_erase.mpr ⟨hDB, hDP⟩, rfl⟩,
                      hmap_pull D (Finset.mem_erase.mpr ⟨hDB, hDP⟩)⟩
            rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, hChoices_card]
          · -- If ¬ (r ≤ k'+1), then PartB = ∅ because any block of size ≥ r needs r ≤ k'+1!
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro P hPall _
            obtain ⟨B₀, hB₀P, _⟩ := hexist_last P hPall
            have hge : r ≤ B₀.card := (Finset.mem_filter.mp hPall).2.2.1 B₀ hB₀P
            have hle : B₀.card ≤ k' + 1 := by
              simpa using Finset.card_le_univ B₀
            omega
        rw [hAll_split, hcardA, hcardB]

end LtsSprint.MO38044

#print axioms LtsSprint.MO38044.rAssocStirling_one_succ
#print axioms LtsSprint.MO38044.rAssocStirling_eq_zero_of_lt
#print axioms LtsSprint.MO38044.rAssocStirling_diag
#print axioms LtsSprint.MO38044.card_rAssocPartition
