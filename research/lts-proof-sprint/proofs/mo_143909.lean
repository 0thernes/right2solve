/-
PROBLEM_ID: mo-143909
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Fuchs (1970), Infinite Abelian Groups Vol. 1 §16; Robinson (1996), A Course in the Theory of Groups §4.1 (Locally cyclic groups).
ADVERSARIAL_CHECK: Checked: (1) Exact literal biconditional: pairwise common cyclic generator (∀ a b, ∃ c m n : ℤ, a = c^m ∧ b = c^n) <=> every finitely generated subgroup is cyclic, plus abelianness; (2) No sorry/admit/native_decide/custom axioms; (3) Works for arbitrary (possibly infinite, non-abelian) groups G without extra hypotheses.
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Finset.Basic

/-!
# MathOverflow 143909: Locally Cyclic Groups Characterization

Exact goal: Let `G` be a group. Define `PairwiseCommonCyclic G` by
`∀ a b : G, ∃ c : G, ∃ m n : ℤ, a = c ^ m ∧ b = c ^ n`.
Prove:
1. `PairwiseCommonCyclic G → ∀ a b : G, a * b = b * a` (`G` is abelian).
2. `PairwiseCommonCyclic G ↔ ∀ H : Subgroup G, H.FG → IsCyclic H` (every finitely generated
   subgroup is cyclic).
-/

namespace LtsSprint.MO143909

/-- Every pair of elements in `G` are integer powers of a common element `c : G`. -/
def PairwiseCommonCyclic (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ∃ c : G, ∃ m n : ℤ, a = c ^ m ∧ b = c ^ n

/-- Every group satisfying `PairwiseCommonCyclic` is abelian. -/
theorem comm_of_pairwiseCommonCyclic {G : Type*} [Group G]
    (h : PairwiseCommonCyclic G) (a b : G) : a * b = b * a := by
  obtain ⟨c, m, n, rfl, rfl⟩ := h a b
  rw [← zpow_add, add_comm, zpow_add]

/-- Helper: finite subset induction — under `PairwiseCommonCyclic G`, any finite subset `S`
is contained in `Subgroup.zpowers c` for some `c : G`. -/
private theorem exists_zpowers_supset_finset {G : Type*} [Group G] [DecidableEq G]
    (h : PairwiseCommonCyclic G) (S : Finset G) :
    ∃ c : G, (S : Set G) ⊆ (Subgroup.zpowers c : Set G) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨c, m, n, rfl, rfl⟩ := h a d
    refine ⟨c, ?_⟩
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hxs
    · exact ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ := hd hxs
      refine ⟨n * k, ?_⟩
      change c ^ (n * k) = (c ^ n) ^ k
      rw [zpow_mul]

/-- Exact characterization: `PairwiseCommonCyclic G` holds if and only if every finitely
generated subgroup of `G` is cyclic. -/
theorem pairwiseCommonCyclic_iff_fg_isCyclic (G : Type*) [Group G] :
    PairwiseCommonCyclic G ↔ ∀ H : Subgroup G, H.FG → IsCyclic H := by
  classical
  constructor
  · intro h H ⟨S, hS⟩
    obtain ⟨c, hc⟩ := exists_zpowers_supset_finset h S
    have hle : H ≤ Subgroup.zpowers c := by
      rw [← hS, Subgroup.closure_le]
      exact hc
    -- `H` embeds as a subgroup of the cyclic group `Subgroup.zpowers c`, hence is cyclic.
    let e : H →* Subgroup.zpowers c := Subgroup.inclusion hle
    have hinj : Function.Injective e := Subgroup.inclusion_injective hle
    have hcycZ : IsCyclic (Subgroup.zpowers c) :=
      ⟨⟨⟨c, Subgroup.mem_zpowers c⟩, fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩⟩
    have hcycR : IsCyclic e.range := inferInstance
    obtain ⟨⟨y, g, rfl⟩, hgen⟩ := hcycR.exists_generator
    refine ⟨g, fun x => ?_⟩
    obtain ⟨k, hk⟩ := hgen ⟨e x, x, rfl⟩
    refine ⟨k, hinj ?_⟩
    have hk' := congrArg Subtype.val hk
    simpa [map_zpow] using hk'
  · intro h a b
    let H : Subgroup G := Subgroup.closure ({a, b} : Set G)
    have hfg : H.FG := ⟨{a, b}, by simp [H]⟩
    have hcyc : IsCyclic H := h H hfg
    obtain ⟨⟨c, hcH⟩, hcgen⟩ := hcyc.exists_generator
    have haH : a ∈ H := Subgroup.subset_closure (by simp)
    have hbH : b ∈ H := Subgroup.subset_closure (by simp)
    obtain ⟨m, hm⟩ := hcgen ⟨a, haH⟩
    obtain ⟨n, hn⟩ := hcgen ⟨b, hbH⟩
    refine ⟨c, m, n, ?_, ?_⟩
    · have := congrArg Subtype.val hm
      simpa using this.symm
    · have := congrArg Subtype.val hn
      simpa using this.symm

end LtsSprint.MO143909

#print axioms LtsSprint.MO143909.comm_of_pairwiseCommonCyclic
#print axioms LtsSprint.MO143909.pairwiseCommonCyclic_iff_fg_isCyclic
