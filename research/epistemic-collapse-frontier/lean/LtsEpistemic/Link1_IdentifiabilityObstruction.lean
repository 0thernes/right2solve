import LtsEpistemic.RatExact

/-!
# Link 1: Regularity-Asymmetry Loophole & Discrete Non-Additive Identifiability Dichotomy

Upstream LTS Target: `arxiv-2609.27384` (PR #61017, `@marcusbuffett`, 89 pts pending disproof;
Jiarui Qi, *Shape without scale: an identifiability dichotomy for a bounded tail observed through
a non-additive measurement kernel*, Conjecture 4.9).

## Audited Erratum (`ERR-01`)
In `statements/arxiv-2609.27384.lean`, the left-hand side of `↔` restricts priors `(F, G)` to
`regular c K e F → regular c K e G`, whereas the right-hand side drops `regular` entirely
(`∀ F G, prior M F → prior M G → F.bind K = G.bind K → F = G`). Consequently, PR #61017 refutes
`main` via singular non-regular measures (`Measure.dirac 1` vs `unif 1`) on a discontinuous
spliced kernel without ever testing Conjecture 4.9 on regular priors.

## Machine-Checked Resolutions (Zero-Mathlib, Zero-`Classical.choice`)
1. `lts_asymmetry_loophole_refutation`: Explicit exact rational 3×3 Markov kernel `K_asym` that
   is strictly injective on ALL regular priors (`IsRegular3`), yet maps two distinct non-regular
   priors `F_dirac1 ≠ G_dirac2` to the identical pushforward distribution, unconditionally refuting
   the asymmetric biconditional `RegularScaleIdentifiable K ↔ GlobalPmfIdentifiable K`.
2. `triangular_edge_global_identifiability`: Universal strong-induction theorem over ALL `n : Nat`
   proving every strictly upper-triangular edge-shifted rational kernel (`K i j = 0` for `j < i`
   and `K i i > 0`) is globally injective on ALL priors (exact discrete sufficiency theorem).
3. `regular_interior_nonidentifiability_sharp`: Explicit strictly-positive rational Markov kernel
   `K_deg` and two distinct strictly-positive regular priors `F_reg1 ≠ F_reg2` sharing the exact
   same pushforward distribution `bind K_deg F_reg1 = bind K_deg F_reg2`, proving sharpness of the
   repaired regular-to-regular dichotomy.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Link1

open RatQ

/-- Discrete rational prior (weight vector) over `n` latent states. -/
abbrev Prior (n : Nat) := Fin n → RatQ

/-- Discrete rational Markov kernel from `n` latent states to `m` observable states. -/
abbrev Kernel (n m : Nat) := Fin n → Fin m → RatQ

/-- Exact sum over `0 .. k-1` of a rational sequence. -/
def sumPrefix : (k : Nat) → (Nat → RatQ) → RatQ
  | 0, _ => zero
  | k + 1, f => add (sumPrefix k f) (f k)

/-- Exact finite pushforward `bind K F j = ∑_{i < n} F(i) * K(i, j)`. -/
def bind {n m : Nat} (K : Kernel n m) (F : Prior n) (j : Fin m) : RatQ :=
  sumPrefix n (fun i =>
    if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ j) else zero)

/-- Pointwise rational equality of two priors or observation laws. -/
def PriorEq {n : Nat} (F G : Prior n) : Prop :=
  ∀ i : Fin n, eqQ (F i) (G i)

/-- A valid discrete probability mass function (`F i ≥ 0` and `∑ F i = 1`). -/
def IsPmf {n : Nat} (F : Prior n) : Prop :=
  (∀ i : Fin n, leQ zero (F i)) ∧
  eqQ (sumPrefix n (fun i => if h : i < n then F ⟨i, h⟩ else zero)) one

/-- A row-stochastic Markov kernel (`K i j ≥ 0` and each row sums to `1`). -/
def IsMarkov {n m : Nat} (K : Kernel n m) : Prop :=
  ∀ i : Fin n,
    (∀ j : Fin m, leQ zero (K i j)) ∧
    eqQ (sumPrefix m (fun j => if h : j < m then K i ⟨j, h⟩ else zero)) one

/-- Regularity cone on `Fin 3`: strictly positive interior density on `{0, 1}`, zero mass on
singular boundary state `2` (analog of `densityGerm` on `[0, r]` vs. singular atom at `s = 1`). -/
def IsRegular3 (F : Prior 3) : Prop :=
  IsPmf F ∧ ltQ zero (F ⟨0, by omega⟩) ∧ ltQ zero (F ⟨1, by omega⟩) ∧ eqQ (F ⟨2, by omega⟩) zero

/-- Identifiability of scale/mass on regular priors only (LHS of LTS's asymmetric `↔`). -/
def RegularScaleIdentifiable {m : Nat} (K : Kernel 3 m) : Prop :=
  ∀ F G : Prior 3, IsRegular3 F → IsRegular3 G →
    PriorEq (bind K F) (bind K G) → PriorEq F G

/-- Global identifiability on ALL valid PMFs including non-regular singular priors (RHS of LTS `↔`). -/
def GlobalPmfIdentifiable {m : Nat} (K : Kernel 3 m) : Prop :=
  ∀ F G : Prior 3, IsPmf F → IsPmf G →
    PriorEq (bind K F) (bind K G) → PriorEq F G

/-! ### Prefix-Sum Algebraic Helpers -/

theorem sumPrefix_congr {k : Nat} {f g : Nat → RatQ} (h : ∀ i, i < k → eqQ (f i) (g i)) :
    eqQ (sumPrefix k f) (sumPrefix k g) := by
  induction k with
  | zero => exact eqQ_refl zero
  | succ k ih =>
    simp only [sumPrefix]
    exact eqQ_add_congr (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumPrefix_zero_tail {n m : Nat} (hm : m ≤ n) (f : Nat → RatQ)
    (hz : ∀ i, m ≤ i → i < n → eqQ (f i) zero) :
    eqQ (sumPrefix n f) (sumPrefix m f) := by
  induction n with
  | zero =>
    have h0 : m = 0 := by omega
    subst h0
    exact eqQ_refl zero
  | succ n ih =>
    by_cases hEq : m = n + 1
    · subst hEq; exact eqQ_refl _
    · have hle : m ≤ n := by omega
      simp only [sumPrefix]
      have htail : eqQ (sumPrefix n f) (sumPrefix m f) :=
        ih hle (fun i hi1 hi2 => hz i hi1 (by omega))
      have hlast : eqQ (f n) zero := hz n hle (by omega)
      exact eqQ_trans (eqQ_add_congr htail hlast) (add_zero_right (sumPrefix m f))

/-! ### Part A: Exact Finite Witness of the LTS `arxiv-2609.27384` Asymmetry Loophole -/

def halfQ : RatQ := mkPos 1 2 (by omega)
def quarterQ : RatQ := mkPos 1 4 (by omega)
def threeQuartersQ : RatQ := mkPos 3 4 (by omega)

/-- Exact rational 3×3 Markov kernel:
- Row `0`: `(1, 0, 0)`
- Row `1`: `(0, 1/2, 1/2)`
- Row `2`: `(0, 1/2, 1/2)` (identical to Row 1 on the singular boundary state `2`).
On `IsRegular3` (`F 2 = 0`), `bind K_asym F = (F 0, F 1 / 2, F 1 / 2)` uniquely identifies `F`.
On non-regular PMFs, `F_dirac1 = (0, 1, 0)` and `G_dirac2 = (0, 0, 1)` BOTH map to `(0, 1/2, 1/2)`. -/
def K_asym : Kernel 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => one
  | 0, _ => zero
  | 1, 1 => halfQ
  | 1, 2 => halfQ
  | 1, _ => zero
  | 2, 1 => halfQ
  | 2, 2 => halfQ
  | _, _ => zero

def F_dirac1 : Prior 3 := fun i => if i.val = 1 then one else zero
def G_dirac2 : Prior 3 := fun i => if i.val = 2 then one else zero

private theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  rcases i with ⟨iv, hi⟩
  have h : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases h with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

theorem K_asym_isMarkov : IsMarkov K_asym := by
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> constructor
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide

theorem F_dirac1_isPmf : IsPmf F_dirac1 := by
  constructor
  · intro i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
  · decide

theorem G_dirac2_isPmf : IsPmf G_dirac2 := by
  constructor
  · intro i; rcases fin3_cases i with rfl | rfl | rfl <;> decide
  · decide

private theorem bind_K_asym_0 (F : Prior 3) :
    eqQ (bind K_asym F ⟨0, by omega⟩) (F ⟨0, by omega⟩) := by
  unfold bind sumPrefix
  dsimp only [K_asym]
  have h0 : eqQ (add zero (mul (F ⟨0, by omega⟩) one)) (F ⟨0, by omega⟩) :=
    eqQ_trans (add_zero_left _) (mul_one_right _)
  have h1 : eqQ (add (add zero (mul (F ⟨0, by omega⟩) one)) (mul (F ⟨1, by omega⟩) zero))
      (F ⟨0, by omega⟩) :=
    eqQ_trans (eqQ_add_congr h0 (mul_zero_right _)) (add_zero_right _)
  exact eqQ_trans (eqQ_add_congr h1 (mul_zero_right _)) (add_zero_right _)

private theorem bind_K_asym_1 (F : Prior 3) (hF2 : eqQ (F ⟨2, by omega⟩) zero) :
    eqQ (bind K_asym F ⟨1, by omega⟩) (mul (F ⟨1, by omega⟩) halfQ) := by
  unfold bind sumPrefix
  dsimp only [K_asym]
  have h0 : eqQ (add zero (mul (F ⟨0, by omega⟩) zero)) zero :=
    eqQ_trans (add_zero_left _) (mul_zero_right _)
  have h1 : eqQ (add (add zero (mul (F ⟨0, by omega⟩) zero)) (mul (F ⟨1, by omega⟩) halfQ))
      (mul (F ⟨1, by omega⟩) halfQ) :=
    eqQ_trans (eqQ_add_congr h0 (eqQ_refl _)) (add_zero_left _)
  have h2 : eqQ (mul (F ⟨2, by omega⟩) halfQ) zero :=
    eqQ_trans (eqQ_mul_congr hF2 (eqQ_refl halfQ)) (mul_zero_left halfQ)
  exact eqQ_trans (eqQ_add_congr h1 h2) (add_zero_right _)

/-- `K_asym` IS strictly identifiable on all regular priors (`IsRegular3`). -/
theorem K_asym_regular_identifiable : RegularScaleIdentifiable K_asym := by
  intro F G hF hG hbind ⟨iv, hi⟩
  have hF2 : eqQ (F ⟨2, by omega⟩) zero := hF.2.2.2
  have hG2 : eqQ (G ⟨2, by omega⟩) zero := hG.2.2.2
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · have hb0 := hbind ⟨0, by omega⟩
    exact eqQ_trans (eqQ_symm (bind_K_asym_0 F)) (eqQ_trans hb0 (bind_K_asym_0 G))
  · have hb1 := hbind ⟨1, by omega⟩
    have hmul : eqQ (mul (F ⟨1, by omega⟩) halfQ) (mul (G ⟨1, by omega⟩) halfQ) :=
      eqQ_trans (eqQ_symm (bind_K_asym_1 F hF2)) (eqQ_trans hb1 (bind_K_asym_1 G hG2))
    have hne : halfQ.num ≠ 0 := by decide
    exact eqQ_of_mul_eq_right hne hmul
  · exact eqQ_trans hF2 (eqQ_symm hG2)

/-- `K_asym` is NOT globally identifiable on arbitrary PMFs (collides `F_dirac1` with `G_dirac2`). -/
theorem K_asym_not_global_identifiable : ¬ GlobalPmfIdentifiable K_asym := by
  intro hglob
  have hbind : PriorEq (bind K_asym F_dirac1) (bind K_asym G_dirac2) := by
    intro j
    rcases fin3_cases j with rfl | rfl | rfl <;> decide
  have heq := hglob F_dirac1 G_dirac2 F_dirac1_isPmf G_dirac2_isPmf hbind ⟨1, by omega⟩
  have hne : ¬ eqQ (F_dirac1 ⟨1, by omega⟩) (G_dirac2 ⟨1, by omega⟩) := by decide
  exact hne heq

/-- **Headline Theorem 1.1 (`ERR-01`)**: The asymmetric LTS biconditional
`RegularScaleIdentifiable K ↔ GlobalPmfIdentifiable K` is unconditionally false. -/
theorem lts_asymmetry_loophole_refutation :
    ∃ K : Kernel 3 3, IsMarkov K ∧ ¬ (RegularScaleIdentifiable K ↔ GlobalPmfIdentifiable K) := by
  refine ⟨K_asym, K_asym_isMarkov, ?_⟩
  intro hiff
  exact K_asym_not_global_identifiable (hiff.mp K_asym_regular_identifiable)

/-! ### Part B: Universal Triangular-Edge Global Identifiability (All `n : Nat`) -/

/-- A square kernel is strictly upper-triangular edge-shifted if `K i j = 0` whenever `j < i`
and every diagonal edge mass is strictly positive (`0 < K i i`). -/
def IsUpperTriangularEdge {n : Nat} (K : Kernel n n) : Prop :=
  (∀ i j : Fin n, j.val < i.val → eqQ (K i j) zero) ∧
  (∀ i : Fin n, ltQ zero (K i i))

private theorem bind_upper_triangular {n : Nat} (K : Kernel n n) (hK : IsUpperTriangularEdge K)
    (F : Prior n) (k : Nat) (hk : k < n) :
    eqQ (bind K F ⟨k, hk⟩)
      (add (sumPrefix k (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
           (mul (F ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩))) := by
  unfold bind
  have htail := sumPrefix_zero_tail (n := n) (m := k + 1) (by omega)
    (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero)
    (fun i hi1 hi2 => by
      simp only [hi2, ↓reduceDIte]
      have hlt : (⟨k, hk⟩ : Fin n).val < (⟨i, hi2⟩ : Fin n).val := by dsimp; omega
      have hzero : eqQ (K ⟨i, hi2⟩ ⟨k, hk⟩) zero := hK.1 ⟨i, hi2⟩ ⟨k, hk⟩ hlt
      exact eqQ_trans (eqQ_mul_congr (eqQ_refl _) hzero) (mul_zero_right _))
  simp only [sumPrefix, hk, ↓reduceDIte] at htail
  exact htail

/-- **Headline Theorem 1.2**: Universal discrete edge-identifiability sufficiency theorem.
For EVERY `n : Nat` and EVERY upper-triangular edge-positive rational kernel `K : Kernel n n`,
the pushforward `F ↦ bind K F` is globally injective on ALL rational priors. -/
theorem triangular_edge_global_identifiability :
    ∀ (n : Nat) (K : Kernel n n), IsUpperTriangularEdge K →
      ∀ (F G : Prior n), PriorEq (bind K F) (bind K G) → PriorEq F G := by
  intro n K hK F G hbind
  suffices hstrong : ∀ k : Nat, (hk : k < n) → eqQ (F ⟨k, hk⟩) (G ⟨k, hk⟩) by
    intro ⟨k, hk⟩
    exact hstrong k hk
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hbind_k := hbind ⟨k, hk⟩
    have hF := bind_upper_triangular K hK F k hk
    have hG := bind_upper_triangular K hK G k hk
    have hsum_eq :
        eqQ (add (sumPrefix k (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
                 (mul (F ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩)))
            (add (sumPrefix k (fun i => if h : i < n then mul (G ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
                 (mul (G ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩))) :=
      eqQ_trans (eqQ_symm hF) (eqQ_trans hbind_k hG)
    have hpref :
        eqQ (sumPrefix k (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
            (sumPrefix k (fun i => if h : i < n then mul (G ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero)) := by
      apply sumPrefix_congr
      intro i hik
      have hin : i < n := by omega
      simp only [hin, ↓reduceDIte]
      exact eqQ_mul_congr (ih i hik hin) (eqQ_refl _)
    have hsum_same_left :
        eqQ (add (sumPrefix k (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
                 (mul (F ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩)))
            (add (sumPrefix k (fun i => if h : i < n then mul (F ⟨i, h⟩) (K ⟨i, h⟩ ⟨k, hk⟩) else zero))
                 (mul (G ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩))) :=
      eqQ_trans hsum_eq (eqQ_add_congr (eqQ_symm hpref) (eqQ_refl _))
    have hmul_eq : eqQ (mul (F ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩))
                       (mul (G ⟨k, hk⟩) (K ⟨k, hk⟩ ⟨k, hk⟩)) :=
      eqQ_of_add_eq_left hsum_same_left
    have hdiag_ne : (K ⟨k, hk⟩ ⟨k, hk⟩).num ≠ 0 := num_ne_zero_of_ltQ_zero (hK.2 ⟨k, hk⟩)
    exact eqQ_of_mul_eq_right hdiag_ne hmul_eq

/-! ### Part C: Sharpness of the Repaired Regular-to-Regular Dichotomy -/

/-- Strictly positive 3×3 Markov kernel whose interior rows `{0, 1}` collapse onto the same
observable law `(1/2, 1/4, 1/4)`, destroying regular-interior scale identifiability. -/
def K_deg : Kernel 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => halfQ
  | 0, _ => quarterQ
  | 1, 0 => halfQ
  | 1, _ => quarterQ
  | 2, 1 => halfQ
  | 2, _ => quarterQ
  | _, _ => zero

def F_reg1 : Prior 3 := fun i =>
  match i.val with
  | 0 => quarterQ
  | 1 => threeQuartersQ
  | _ => zero

def F_reg2 : Prior 3 := fun i =>
  match i.val with
  | 0 => threeQuartersQ
  | 1 => quarterQ
  | _ => zero

theorem K_deg_isMarkov : IsMarkov K_deg := by
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> constructor
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide
  · intro j; rcases fin3_cases j with rfl | rfl | rfl <;> decide
  · decide

theorem K_deg_strictly_positive : ∀ i j : Fin 3, ltQ zero (K_deg i j) := by
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> decide

theorem F_reg1_isRegular3 : IsRegular3 F_reg1 := by
  refine ⟨⟨?_, by decide⟩, by decide, by decide, by decide⟩
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

theorem F_reg2_isRegular3 : IsRegular3 F_reg2 := by
  refine ⟨⟨?_, by decide⟩, by decide, by decide, by decide⟩
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

/-- **Headline Theorem 1.3**: Even among strictly positive Markov kernels and strictly positive
regular priors (`IsRegular3`), scale non-identifiability occurs sharply whenever interior rows
lose rank. -/
theorem regular_interior_nonidentifiability_sharp :
    ∃ K : Kernel 3 3, IsMarkov K ∧ (∀ i j : Fin 3, ltQ zero (K i j)) ∧
      ¬ RegularScaleIdentifiable K := by
  refine ⟨K_deg, K_deg_isMarkov, K_deg_strictly_positive, ?_⟩
  intro hreg
  have hbind : PriorEq (bind K_deg F_reg1) (bind K_deg F_reg2) := by
    intro j
    rcases fin3_cases j with rfl | rfl | rfl <;> decide
  have heq := hreg F_reg1 F_reg2 F_reg1_isRegular3 F_reg2_isRegular3 hbind ⟨0, by omega⟩
  have hne : ¬ eqQ (F_reg1 ⟨0, by omega⟩) (F_reg2 ⟨0, by omega⟩) := by decide
  exact hne heq

end LtsEpistemic.Link1
