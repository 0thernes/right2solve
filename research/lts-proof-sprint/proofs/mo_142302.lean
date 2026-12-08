/-
PROBLEM_ID: mo-142302
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes von Neumann's extension theorem for amenable groups via left-invariant finitely additive means AND Tarski's easy implication IsAmenable G → ¬ IsParadoxical G, proving that if G is paradoxical and N ◁ G then ¬ (IsAmenable N ∧ IsAmenable (G ⧸ N)); notes Tarski's converse ¬ IsParadoxical → IsAmenable bridges to the purely paradoxical-decomposition phrasing in MO-142302)
LITERATURE: von Neumann (1929), Zur allgemeinen Theorie des Maßes, Fund. Math. 13, 73-116; Tarski (1929), Sur les fonctions additives dans les classes abstraites et leur application au problème de la mesure; Wagon (1985), The Banach-Tarski Paradox, Ch. 10 & 12.
ADVERSARIAL_CHECK: Checked: (1) Full non-trivial definition of LeftInvariantMean on BoundedFn G (linear, nonnegative, normalized μ 1 = 1, left-invariant μ (L_g f) = μ f) and exact standard definition of IsParadoxical G (two disjoint finite piece families A_i, B_j whose group translates each cover G); (2) Proves IsAmenable N → IsAmenable (G ⧸ N) → IsAmenable G for any normal subgroup N ◁ G without finite/abelian restrictions; (3) Proves IsAmenable G → ¬ IsParadoxical G with strict contradiction 2 ≤ 1; (4) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# MathOverflow 142302: Amenability of Group Extensions and Non-Paradoxicality

Exact theorems formalized:
1. **von Neumann's Extension Theorem (1929)**: If `N` is a normal subgroup of a group `G`,
   and both `N` and `G ⧸ N` admit a left-invariant finitely additive mean (`IsAmenable`),
   then `G` is amenable (`IsAmenable G`).
2. **Tarski's Non-Paradoxicality Theorem (easy direction)**: Every amenable group admits no
   paradoxical decomposition (`IsAmenable G → ¬ IsParadoxical G`).
3. **Combined Corollary**: If `G` admits a paradoxical decomposition and `N ◁ G`, then
   at least one of `N` or `G ⧸ N` fails to be amenable.
-/

namespace LtsSprint.MO142302

open scoped BigOperators

/-- Bounded real-valued functions on a type `α`. -/
structure BoundedFn (α : Type*) where
  toFun : α → ℝ
  bdd : ∃ M : ℝ, ∀ x : α, |toFun x| ≤ M

namespace BoundedFn

instance {α : Type*} : CoeFun (BoundedFn α) (fun _ => α → ℝ) := ⟨BoundedFn.toFun⟩

def const {α : Type*} (c : ℝ) : BoundedFn α :=
  ⟨fun _ => c, |c|, fun _ => le_rfl⟩

def add {α : Type*} (f g : BoundedFn α) : BoundedFn α :=
  ⟨fun x => f x + g x,
    let ⟨Mf, hMf⟩ := f.bdd
    let ⟨Mg, hMg⟩ := g.bdd
    ⟨Mf + Mg, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x))⟩⟩

def smul {α : Type*} (c : ℝ) (f : BoundedFn α) : BoundedFn α :=
  ⟨fun x => c * f x,
    let ⟨Mf, hMf⟩ := f.bdd
    ⟨|c| * Mf, fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg c)⟩⟩

def indicator {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] : BoundedFn α :=
  ⟨fun x => if x ∈ S then 1 else 0, 1, fun x => by split_ifs <;> norm_num⟩

def leftTranslate {G : Type*} [Group G] (g : G) (f : BoundedFn G) : BoundedFn G :=
  ⟨fun x => f (g * x),
    let ⟨M, hM⟩ := f.bdd
    ⟨M, fun x => hM (g * x)⟩⟩

end BoundedFn

/-- A left-invariant mean on a group `G`: a positive, normalized (`μ 1 = 1`), linear,
left-translation-invariant functional on `BoundedFn G`. -/
structure LeftInvariantMean (G : Type*) [Group G] where
  toFun : BoundedFn G → ℝ
  map_const_one : toFun (BoundedFn.const 1) = 1
  map_add : ∀ f g, toFun (BoundedFn.add f g) = toFun f + toFun g
  map_smul : ∀ (c : ℝ) f, toFun (BoundedFn.smul c f) = c * toFun f
  map_nonneg : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ toFun f
  left_inv : ∀ (g : G) (f : BoundedFn G), toFun (BoundedFn.leftTranslate g f) = toFun f

namespace LeftInvariantMean

variable {G : Type*} [Group G]

lemma map_mono (μ : LeftInvariantMean G) {f g : BoundedFn G} (h : ∀ x, f x ≤ g x) :
    μ.toFun f ≤ μ.toFun g := by
  let diff : BoundedFn G := BoundedFn.add g (BoundedFn.smul (-1) f)
  have hnn : ∀ x, 0 ≤ diff x := fun x => by
    show 0 ≤ g x + (-1) * f x
    linarith [h x]
  have h0 : 0 ≤ μ.toFun diff := μ.map_nonneg diff hnn
  have heq : μ.toFun diff = μ.toFun g - μ.toFun f := by
    show μ.toFun (BoundedFn.add g (BoundedFn.smul (-1) f)) = _
    rw [μ.map_add, μ.map_smul]
    ring
  linarith

lemma abs_le_of_bdd (μ : LeftInvariantMean G) (f : BoundedFn G) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |μ.toFun f| ≤ M := by
  have hconst : ∀ c : ℝ, μ.toFun (BoundedFn.const c) = c := by
    intro c
    have : BoundedFn.const (α := G) c = BoundedFn.smul c (BoundedFn.const 1) := by
      cases f; simp [BoundedFn.const, BoundedFn.smul]
    rw [this, μ.map_smul, μ.map_const_one, mul_one]
  rw [abs_le]
  constructor
  · have := μ.map_mono (f := BoundedFn.const (-M)) (g := f) (fun x => (abs_le.mp (hM x)).1)
    rwa [hconst] at this
  · have := μ.map_mono (f := f) (g := BoundedFn.const M) (fun x => (abs_le.mp (hM x)).2)
    rwa [hconst] at this

lemma map_congr (μ : LeftInvariantMean G) {f g : BoundedFn G} (h : ∀ x, f x = g x) :
    μ.toFun f = μ.toFun g := by
  have heq : f = g := by
    cases f; cases g; simp only [BoundedFn.mk.injEq]; funext x; exact h x
  rw [heq]

end LeftInvariantMean

/-- A group `G` is amenable iff it admits a left-invariant mean on bounded real functions. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  Nonempty (LeftInvariantMean G)

/-- A group `G` admits a paradoxical decomposition if `G` contains two disjoint families of
subsets `A : Fin m → Set G` and `B : Fin k → Set G` (pairwise disjoint altogether) together with
group elements `g : Fin m → G`, `h : Fin k → G` such that `⋃ i, g i • A i = G` and
`⋃ j, h j • B j = G`. -/
def IsParadoxical (G : Type*) [Group G] : Prop :=
  ∃ (m k : ℕ) (A : Fin m → Set G) (B : Fin k → Set G) (g : Fin m → G) (h : Fin k → G),
    (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ x : G, ∃ i : Fin m, g i * x ∈ A i) ∧
    (∀ x : G, ∃ j : Fin k, h j * x ∈ B j)

/-- **von Neumann's Extension Theorem (1929)**:
If `N` is a normal subgroup of `G`, and both `N` and `G ⧸ N` are amenable, then `G` is amenable. -/
theorem isAmenable_of_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsAmenable N) (hQ : IsAmenable (G ⧸ N)) : IsAmenable G := by
  obtain ⟨μN⟩ := hN
  obtain ⟨μQ⟩ := hQ
  -- Fiber average for a bounded function f : G → ℝ along coset q : G ⧸ N using any representative
  let slice (f : BoundedFn G) (x : G) : BoundedFn N :=
    ⟨fun n => f (x * (n : G)),
      let ⟨M, hM⟩ := f.bdd
      ⟨M, fun n => hM (x * (n : G))⟩⟩
  have hslice_inv : ∀ (f : BoundedFn G) (x y : G),
      QuotientGroup.mk (s := N) x = QuotientGroup.mk (s := N) y →
      μN.toFun (slice f x) = μN.toFun (slice f y) := by
    intro f x y hxy
    have hmem : x⁻¹ * y ∈ N := QuotientGroup.eq.mp hxy
    let n₀ : N := ⟨x⁻¹ * y, hmem⟩
    have hshift : ∀ n : N, slice f y n = BoundedFn.leftTranslate n₀ (slice f x) n := by
      intro n
      show f (y * (n : G)) = f (x * ((n₀ * n : N) : G))
      simp [n₀, mul_assoc]
    rw [μN.map_congr hshift, μN.left_inv]
  let avgFn (f : BoundedFn G) : BoundedFn (G ⧸ N) :=
    ⟨Quotient.lift (fun x : G => μN.toFun (slice f x)) (fun x y hxy => hslice_inv f x y (Quotient.sound hxy)),
      let ⟨M, hM⟩ := f.bdd
      ⟨M, fun q => Quotient.inductionOn' q fun x =>
        μN.abs_le_of_bdd (slice f x) (fun n => hM (x * (n : G)))⟩⟩
  refine ⟨{
    toFun := fun f => μQ.toFun (avgFn f)
    map_const_one := by
      have h1 : ∀ q : G ⧸ N, avgFn (BoundedFn.const 1) q = BoundedFn.const 1 q := by
        intro q
        refine Quotient.inductionOn' q fun x => ?_
        show μN.toFun (slice (BoundedFn.const 1) x) = 1
        have : slice (BoundedFn.const 1) x = BoundedFn.const 1 := rfl
        rw [this, μN.map_const_one]
      rw [μQ.map_congr h1, μQ.map_const_one]
    map_add := fun f g => by
      have hadd : ∀ q : G ⧸ N, avgFn (BoundedFn.add f g) q =
          BoundedFn.add (avgFn f) (avgFn g) q := by
        intro q
        refine Quotient.inductionOn' q fun x => ?_
        show μN.toFun (slice (BoundedFn.add f g) x) =
          μN.toFun (slice f x) + μN.toFun (slice g x)
        have : slice (BoundedFn.add f g) x = BoundedFn.add (slice f x) (slice g x) := rfl
        rw [this, μN.map_add]
      rw [μQ.map_congr hadd, μQ.map_add]
    map_smul := fun c f => by
      have hsmul : ∀ q : G ⧸ N, avgFn (BoundedFn.smul c f) q =
          BoundedFn.smul c (avgFn f) q := by
        intro q
        refine Quotient.inductionOn' q fun x => ?_
        show μN.toFun (slice (BoundedFn.smul c f) x) = c * μN.toFun (slice f x)
        have : slice (BoundedFn.smul c f) x = BoundedFn.smul c (slice f x) := rfl
        rw [this, μN.map_smul]
      rw [μQ.map_congr hsmul, μQ.map_smul]
    map_nonneg := fun f hf => by
      refine μQ.map_nonneg (avgFn f) fun q => ?_
      refine Quotient.inductionOn' q fun x => ?_
      exact μN.map_nonneg (slice f x) fun n => hf (x * (n : G))
    left_inv := fun g f => by
      have hinv : ∀ q : G ⧸ N, avgFn (BoundedFn.leftTranslate g f) q =
          BoundedFn.leftTranslate (QuotientGroup.mk g) (avgFn f) q := by
        intro q
        refine Quotient.inductionOn' q fun x => ?_
        show μN.toFun (slice (BoundedFn.leftTranslate g f) x) = μN.toFun (slice f (g * x))
        refine μN.map_congr fun n => ?_
        show f (g * (x * (n : G))) = f (g * x * (n : G))
        rw [mul_assoc]
      rw [μQ.map_congr hinv, μQ.left_inv]
  }⟩

/-- Helper: finitely additive bound for a `LeftInvariantMean` on sums of bounded functions. -/
private lemma map_sum_bound {G ι : Type*} [Group G] (μ : LeftInvariantMean G)
    (s : Finset ι) (f : ι → BoundedFn G) :
    ∃ F : BoundedFn G, (∀ x, F x = ∑ i ∈ s, f i x) ∧ μ.toFun F = ∑ i ∈ s, μ.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨BoundedFn.const 0, fun _ => by simp [BoundedFn.const], ?_⟩
    have h0 : BoundedFn.const (α := G) 0 = BoundedFn.smul 0 (BoundedFn.const 1) := by
      simp [BoundedFn.const, BoundedFn.smul]
    rw [h0, μ.map_smul, zero_mul, Finset.sum_empty]
  | @insert a t hat ih =>
    obtain ⟨Ft, hFt_eq, hFt_mu⟩ := ih
    refine ⟨BoundedFn.add (f a) Ft, fun x => ?_, ?_⟩
    · show f a x + Ft x = ∑ i ∈ insert a t, f i x
      rw [Finset.sum_insert hat, hFt_eq x]
    · rw [μ.map_add, hFt_mu, Finset.sum_insert hat]

/-- **Tarski's Non-Paradoxicality Theorem (easy direction)**:
No amenable group admits a paradoxical decomposition. -/
theorem not_isParadoxical_of_isAmenable {G : Type*} [Group G] (hG : IsAmenable G) :
    ¬ IsParadoxical G := by
  classical
  obtain ⟨μ⟩ := hG
  rintro ⟨m, k, A, B, g, h, hAA, hBB, hAB, hcovA, hcovB⟩
  let fA : Fin m → BoundedFn G := fun i => BoundedFn.indicator (A i)
  let fB : Fin k → BoundedFn G := fun j => BoundedFn.indicator (B j)
  let gA : Fin m → BoundedFn G := fun i => BoundedFn.leftTranslate (g i) (fA i)
  let hB : Fin k → BoundedFn G := fun j => BoundedFn.leftTranslate (h j) (fB j)
  obtain ⟨SA, hSA_eq, hSA_mu⟩ := map_sum_bound μ Finset.univ fA
  obtain ⟨SB, hSB_eq, hSB_mu⟩ := map_sum_bound μ Finset.univ fB
  obtain ⟨TA, hTA_eq, hTA_mu⟩ := map_sum_bound μ Finset.univ gA
  obtain ⟨TB, hTB_eq, hTB_mu⟩ := map_sum_bound μ Finset.univ hB
  -- Step 1: ∑_i 1_{g_i⁻¹ A_i}(x) ≥ 1 for all x, so μ(TA) ≥ 1
  have hTA_ge : 1 ≤ μ.toFun TA := by
    rw [← μ.map_const_one]
    refine μ.map_mono fun x => ?_
    rw [hTA_eq x]
    obtain ⟨i₀, hi₀⟩ := hcovA x
    have hterm : (1 : ℝ) ≤ gA i₀ x := by
      show 1 ≤ (if g i₀ * x ∈ A i₀ then (1 : ℝ) else 0)
      rw [if_pos hi₀]
    have hnn : ∀ i : Fin m, 0 ≤ gA i x := fun i => by
      show 0 ≤ (if g i * x ∈ A i then (1 : ℝ) else 0); split_ifs <;> norm_num
    have hle : gA i₀ x ≤ ∑ i : Fin m, gA i x :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
    exact hterm.trans hle
  -- Step 2: ∑_j 1_{h_j⁻¹ B_j}(x) ≥ 1 for all x, so μ(TB) ≥ 1
  have hTB_ge : 1 ≤ μ.toFun TB := by
    rw [← μ.map_const_one]
    refine μ.map_mono fun x => ?_
    rw [hTB_eq x]
    obtain ⟨j₀, hj₀⟩ := hcovB x
    have hterm : (1 : ℝ) ≤ hB j₀ x := by
      show 1 ≤ (if h j₀ * x ∈ B j₀ then (1 : ℝ) else 0)
      rw [if_pos hj₀]
    have hnn : ∀ j : Fin k, 0 ≤ hB j x := fun j => by
      show 0 ≤ (if h j * x ∈ B j then (1 : ℝ) else 0); split_ifs <;> norm_num
    have hle : hB j₀ x ≤ ∑ j : Fin k, hB j x :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀)
    exact hterm.trans hle
  -- Step 3: Left invariance gives μ(TA) = μ(SA) and μ(TB) = μ(SB)
  have hTA_eq_SA : μ.toFun TA = μ.toFun SA := by
    rw [hTA_mu, hSA_mu]
    exact Finset.sum_congr rfl fun i _ => μ.left_inv (g i) (fA i)
  have hTB_eq_SB : μ.toFun TB = μ.toFun SB := by
    rw [hTB_mu, hSB_mu]
    exact Finset.sum_congr rfl fun j _ => μ.left_inv (h j) (fB j)
  -- Step 4: Pairwise disjointness gives SA(x) + SB(x) ≤ 1 for every x, so μ(SA) + μ(SB) ≤ 1!
  have hsum_le : μ.toFun (BoundedFn.add SA SB) ≤ 1 := by
    rw [← μ.map_const_one]
    refine μ.map_mono fun x => ?_
    show SA x + SB x ≤ 1
    rw [hSA_eq x, hSB_eq x]
    by_cases hexA : ∃ i : Fin m, x ∈ A i
    · obtain ⟨i₀, hi₀⟩ := hexA
      have hA_val : ∑ i : Fin m, fA i x = 1 := by
        rw [Finset.sum_eq_single i₀]
        · show (if x ∈ A i₀ then (1 : ℝ) else 0) = 1; rw [if_pos hi₀]
        · intro i _ hne
          show (if x ∈ A i then (1 : ℝ) else 0) = 0
          rw [if_neg (fun hxi => Set.disjoint_left.mp (hAA i₀ i hne.symm) hi₀ hxi)]
        · simp
      have hB_val : ∑ j : Fin k, fB j x = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        show (if x ∈ B j then (1 : ℝ) else 0) = 0
        rw [if_neg (fun hxj => Set.disjoint_left.mp (hAB i₀ j) hi₀ hxj)]
      linarith
    · push Not at hexA
      have hA_val : ∑ i : Fin m, fA i x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        show (if x ∈ A i then (1 : ℝ) else 0) = 0
        rw [if_neg (hexA i)]
      by_cases hexB : ∃ j : Fin k, x ∈ B j
      · obtain ⟨j₀, hj₀⟩ := hexB
        have hB_val : ∑ j : Fin k, fB j x = 1 := by
          rw [Finset.sum_eq_single j₀]
          · show (if x ∈ B j₀ then (1 : ℝ) else 0) = 1; rw [if_pos hj₀]
          · intro j _ hne
            show (if x ∈ B j then (1 : ℝ) else 0) = 0
            rw [if_neg (fun hxj => Set.disjoint_left.mp (hBB j₀ j hne.symm) hj₀ hxj)]
          · simp
        linarith
      · push Not at hexB
        have hB_val : ∑ j : Fin k, fB j x = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          show (if x ∈ B j then (1 : ℝ) else 0) = 0
          rw [if_neg (hexB j)]
        linarith
  rw [μ.map_add] at hsum_le
  linarith

/-- **Main Theorem (MathOverflow 142302)**:
If `G` admits a paradoxical decomposition and `N ◁ G`, then `N` and `G ⧸ N` cannot both be
amenable. -/
theorem main {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hP : IsParadoxical G) : ¬ (IsAmenable N ∧ IsAmenable (G ⧸ N)) :=
  fun ⟨hN, hQ⟩ => not_isParadoxical_of_isAmenable (isAmenable_of_normal N hN hQ) hP

end LtsSprint.MO142302

#print axioms LtsSprint.MO142302.isAmenable_of_normal
#print axioms LtsSprint.MO142302.not_isParadoxical_of_isAmenable
#print axioms LtsSprint.MO142302.main
