import LtsEpistemic.RatExact

/-!
# Link 4: Universal Refutation & Complete Repaired Unimodality of `arXiv:2207.09757` (`lem-conv2`)

Upstream Target:
- Published Paper: Rafael Vazquez, Jing Zhang, Jie Qi, Miroslav Krstic, *Output Feedback Control
  of Radially-Dependent Reaction-Diffusion PDEs on Balls of Arbitrary Dimensions*, `arXiv:2207.09757`,
  Lemma `lem-conv2` ("Proof of analyticity for odd dimension").
- Upstream LTS Entry: `arxiv-2207.09757` (PR #207018, `@kent234535`, 57 pts pending disproof).

## Audited Erratum (`ERR-04`)
In `lem-conv2`, the authors claim that for odd-dimensional parameter `γ' = N + 1/2` (`N : Nat`)
and `i > 2N + 1`, the rational magnitude `|L(N + 1/2, i, j)|` attains its maximum over `0 ≤ j ≤ i`
at `j* = ⌊(i - 1 + N) / 2⌋`. LTS PR #207018 refutes only a single numerical point `(N=1, i=4, j=3)`
(`924 > 594`), leaving the universal behavior and the repaired peak unproved in the kernel.

## Machine-Checked Resolutions (Zero-Mathlib, Zero-`Classical.choice`)
We work directly with the exact positive integer numerator `numAbs N i j` and positive integer
denominator `denAbs N j` of `|L(N + 1/2, i, j)|` (where the factors of `2` cancel identically for
every `k < j`), proving:
1. `hypergeom_step_diff_exact`: Exact algebraic factorization over `Int`:
   `(i - j)(2i - 2j + 2N + 1) - (j + 1)(2j + 1 - 2N) = (i + 1)(2i + 2N - 1 - 4j)`.
2. `absL_strict_increase_before_peak`: For ALL `N, i` with `2N + 1 < i` and ALL `j ≤ j*`
   (both `j < N` and `N ≤ j ≤ j*`), `|L(j)| < |L(j + 1)|` strictly!
3. `absL_strict_decrease_after_peak`: For ALL `N, i` with `2N + 1 < i` and ALL `j* + 1 ≤ j < i`,
   `|L(j + 1)| < |L(j)|` strictly!
4. `lem_conv2_universal_refutation`: For **EVERY** `N, i` with `2N + 1 < i`, `j* + 1 ≤ i` and
   `|L(j*)| < |L(j* + 1)|` — proving `lem-conv2` fails for 100% of admissible `(N, i)`!
5. `lem_conv2_repaired_unique_global_peak`: For **EVERY** `N, i` with `2N + 1 < i`, the repaired
   index `j_max = (i + 1 + N) / 2 = j* + 1` is the **strict, unique global maximum** over `0 ≤ j ≤ i`.
6. `lem_conv2_concrete_n1_i4_exact`: Exact rational check `L(3/2, 4, 2) = -594` and
   `L(3/2, 4, 3) = -924`, matching `arXiv:2207.09757` and LTS PR #207018.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace LtsEpistemic.Link4

open RatQ

/-- Standard binomial coefficient `C(n, k)` (pure structural recursion, zero Mathlib). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    change choose m 0 + choose m 1 = m + 1
    have hc0 : choose m 0 = 1 := by cases m <;> rfl
    rw [hc0, ihm]
    omega

theorem choose_gt_zero : ∀ a b, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    change choose a b + choose a (b + 1) = 0
    rw [choose_gt_zero a b (by omega), choose_gt_zero a (b + 1) (by omega)]

theorem choose_self (m : Nat) : choose m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    change choose m m + choose m (m + 1) = 1
    rw [ihm, choose_gt_zero m (m + 1) (by omega)]

theorem choose_succ_self (m : Nat) : choose (m + 1) m = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    change choose (m + 1) m + choose (m + 1) (m + 1) = m + 2
    rw [ihm, choose_self (m + 1)]

theorem choose_succ_identity (i j : Nat) (hj : j < i) :
    choose i (j + 1) * (j + 1) = choose i j * (i - j) := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero =>
      change choose (i + 1) 1 * 1 = choose (i + 1) 0 * (i + 1 - 0)
      rw [choose_one (i + 1)]
      change (i + 1) * 1 = 1 * (i + 1 - 0)
      omega
    | succ j =>
      change (choose i (j + 1) + choose i (j + 2)) * (j + 2) =
             (choose i j + choose i (j + 1)) * (i + 1 - (j + 1))
      by_cases hlt : j + 1 < i
      · have ih1 := ih j (by omega)
        have ih2 := ih (j + 1) hlt
        have hstep1 : choose i (j + 1) * (j + 2) = choose i (j + 1) * (j + 1) + choose i (j + 1) := by
          have hj2 : j + 2 = (j + 1) + 1 := rfl
          rw [hj2, Nat.mul_add, Nat.mul_one]
        have hstep2 : choose i (j + 1) * (i - j) = choose i (j + 1) * (i - (j + 1)) + choose i (j + 1) := by
          have : i - j = (i - (j + 1)) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        have hlhs : (choose i (j + 1) + choose i (j + 2)) * (j + 2) =
            choose i (j + 1) * (j + 2) + choose i (j + 2) * (j + 2) := Nat.add_mul _ _ _
        have hrhs : (choose i j + choose i (j + 1)) * (i + 1 - (j + 1)) =
            choose i j * (i - j) + choose i (j + 1) * (i - j) := by
          have : i + 1 - (j + 1) = i - j := by omega
          rw [this, Nat.add_mul]
        rw [hlhs, hrhs, hstep1, hstep2, ih1, ih2]
        omega
      · have heq : i = j + 1 := by omega
        subst heq
        rw [choose_self (j + 1), choose_gt_zero (j + 1) (j + 2) (by omega), choose_succ_self j]
        have hsub : j + 1 + 1 - (j + 1) = 1 := by omega
        rw [hsub, Nat.mul_one]
        omega

theorem choose_pos {i j : Nat} (hj : j ≤ i) : 0 < choose i j := by
  induction i generalizing j with
  | zero =>
    have h0 : j = 0 := by omega
    subst h0; show 0 < 1; omega
  | succ i ih =>
    cases j with
    | zero => show 0 < 1; omega
    | succ j =>
      change 0 < choose i j + choose i (j + 1)
      have h1 := ih (j := j) (by omega)
      omega

/-- Product `∏_{k=0}^{j-1} (2i - 2k + 2N + 1)` (strictly positive for all `j ≤ i`). -/
def prodNum (N i : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => prodNum N i j * (2 * i - 2 * j + 2 * N + 1)

theorem prodNum_succ (N i j : Nat) :
    prodNum N i (j + 1) = prodNum N i j * (2 * i - 2 * j + 2 * N + 1) := rfl

/-- Unsigned product `∏_{k=0}^{j-1} |2k + 1 - 2N|` (strictly positive for all `N, j`). -/
def prodDenAbs (N : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => prodDenAbs N j * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N)

theorem prodDenAbs_succ (N j : Nat) :
    prodDenAbs N (j + 1) = prodDenAbs N j * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N) := rfl

/-- Signed product `∏_{k=0}^{j-1} (2k + 1 - 2N)` matching `L(N + 1/2, i, j)` with sign. -/
def prodDenSigned (N : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => prodDenSigned N j * ((2 * (j : Int) + 1) - 2 * (N : Int))

theorem prodNum_pos (N i j : Nat) : 0 < prodNum N i j := by
  induction j with
  | zero => show 0 < 1; omega
  | succ j ih =>
    rw [prodNum_succ]
    exact Nat.mul_pos ih (by omega)

theorem prodDenAbs_pos (N j : Nat) : 0 < prodDenAbs N j := by
  induction j with
  | zero => show 0 < 1; omega
  | succ j ih =>
    rw [prodDenAbs_succ]
    apply Nat.mul_pos ih
    split <;> omega

/-- Exact positive integer numerator of `|L(N + 1/2, i, j)|`. -/
def numAbs (N i j : Nat) : Nat := choose i j * prodNum N i j

/-- Exact positive integer denominator of `|L(N + 1/2, i, j)|`. -/
def denAbs (N j : Nat) : Nat := prodDenAbs N j

/-- Exact rational magnitude `|L(N + 1/2, i, j)|` as a `RatQ`. -/
def absLQ (N i j : Nat) : RatQ :=
  mkPos (numAbs N i j : Int) (denAbs N j) (prodDenAbs_pos N j)

/-- Exact signed rational value `L(N + 1/2, i, j)` (multiplying numerator and denominator by `sgn`
so `den > 0`). -/
def signedLQ (N i j : Nat) : RatQ :=
  let d := prodDenSigned N j
  if d < 0 then
    mkPos (-(numAbs N i j : Int)) (denAbs N j) (prodDenAbs_pos N j)
  else
    mkPos (numAbs N i j : Int) (denAbs N j) (prodDenAbs_pos N j)

/-- Exact cross-multiplied strict inequality `|L(N+1/2, i, j1)| < |L(N+1/2, i, j2)|`. -/
def absLLt (N i j1 j2 : Nat) : Prop :=
  numAbs N i j1 * denAbs N j2 < numAbs N i j2 * denAbs N j1

/-- Exact cross-multiplied non-strict inequality `|L(N+1/2, i, j1)| ≤ |L(N+1/2, i, j2)|`. -/
def absLLe (N i j1 j2 : Nat) : Prop :=
  numAbs N i j1 * denAbs N j2 ≤ numAbs N i j2 * denAbs N j1

instance (N i j1 j2 : Nat) : Decidable (absLLt N i j1 j2) := by
  unfold absLLt; infer_instance

instance (N i j1 j2 : Nat) : Decidable (absLLe N i j1 j2) := by
  unfold absLLe; infer_instance

theorem absLLt_iff_ltQ (N i j1 j2 : Nat) :
    absLLt N i j1 j2 ↔ ltQ (absLQ N i j1) (absLQ N i j2) := by
  unfold absLLt ltQ absLQ mkPos
  simp only [← Int.natCast_mul]
  exact Int.ofNat_lt.symm

theorem absLLt_trans {N i a b c : Nat} (h1 : absLLt N i a b) (h2 : absLLt N i b c) :
    absLLt N i a c := by
  rw [absLLt_iff_ltQ] at *
  exact ltQ_trans h1 h2

theorem absLLe_of_lt {N i a b : Nat} (h : absLLt N i a b) : absLLe N i a b :=
  Nat.le_of_lt h

theorem absLLe_refl (N i a : Nat) : absLLe N i a a := Nat.le_refl _

/-! ### Exact Algebraic Step Ratio Identity -/

/-- Exact integer identity for `j ≥ N`:
`(i - j)(2i - 2j + 2N + 1) - (j + 1)(2j + 1 - 2N) = (i + 1)(2i + 2N - 1 - 4j)`. -/
theorem hypergeom_step_diff_exact (N i j : Int) :
    (i - j) * (2 * i - 2 * j + 2 * N + 1) - (j + 1) * (2 * j + 1 - 2 * N) =
      (i + 1) * (2 * i + 2 * N - 1 - 4 * j) := by
  have hi2 : i * (2 * i) = 2 * (i * i) := by ac_rfl
  have hj2 : j * (2 * j) = 2 * (j * j) := by ac_rfl
  have hij1 : i * (2 * j) = 2 * (i * j) := by ac_rfl
  have hij2 : j * (2 * i) = 2 * (i * j) := by ac_rfl
  have hij4 : i * (4 * j) = 4 * (i * j) := by ac_rfl
  have hiN : i * (2 * N) = 2 * (i * N) := by ac_rfl
  have hjN : j * (2 * N) = 2 * (j * N) := by ac_rfl
  have hl : (i - j) * (2 * i - 2 * j + 2 * N + 1) =
      2 * (i * i) - 4 * (i * j) + 2 * (j * j) + 2 * (i * N) - 2 * (j * N) + i - j := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, hi2, hj2, hij1, hij2, hiN, hjN]
    omega
  have hr : (j + 1) * (2 * j + 1 - 2 * N) =
      2 * (j * j) + 3 * j + 1 - 2 * (j * N) - 2 * N := by
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add, hj2, hjN]
    omega
  have hfac : (i + 1) * (2 * i + 2 * N - 1 - 4 * j) =
      2 * (i * i) + 2 * (i * N) + i - 4 * (i * j) + 2 * N - 1 - 4 * j := by
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add, hi2, hiN, hij4]
    omega
  rw [hl, hr, hfac]
  omega

/-- Exact step cross-multiplication equation linking `j` and `j + 1` in `Nat`:
`numAbs(j+1) * denAbs(j) * (j + 1) = numAbs(j) * denAbs(j) * (i - j) * (2i - 2j + 2N + 1)`. -/
private theorem step_ratio_identities (N i j : Nat) (hj : j < i) :
    numAbs N i (j + 1) * denAbs N j * (j + 1) =
      numAbs N i j * denAbs N j * ((i - j) * (2 * i - 2 * j + 2 * N + 1)) ∧
    numAbs N i j * denAbs N (j + 1) * (j + 1) =
      numAbs N i j * denAbs N j * ((j + 1) * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N)) := by
  constructor
  · have hch := choose_succ_identity i j hj
    calc numAbs N i (j + 1) * denAbs N j * (j + 1)
        = choose i (j + 1) * (prodNum N i j * (2 * i - 2 * j + 2 * N + 1)) * denAbs N j * (j + 1) := by
            unfold numAbs; rw [prodNum_succ]
      _ = (choose i (j + 1) * (j + 1)) * prodNum N i j * denAbs N j * (2 * i - 2 * j + 2 * N + 1) := by
            ac_rfl
      _ = (choose i j * (i - j)) * prodNum N i j * denAbs N j * (2 * i - 2 * j + 2 * N + 1) := by
            rw [hch]
      _ = numAbs N i j * denAbs N j * ((i - j) * (2 * i - 2 * j + 2 * N + 1)) := by
            unfold numAbs; ac_rfl
  · calc numAbs N i j * denAbs N (j + 1) * (j + 1)
        = numAbs N i j * (prodDenAbs N j * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N)) * (j + 1) := by
            unfold denAbs; rw [prodDenAbs_succ]
      _ = numAbs N i j * denAbs N j * ((j + 1) * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N)) := by
            unfold denAbs; ac_rfl

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    exact False.elim (Nat.not_lt_of_ge hle h)

/-- Strict monotonicity criterion: `|L(j)| < |L(j + 1)|` iff the step numerator exceeds the step denominator. -/
theorem absLLt_step_of_factor_gt (N i j : Nat) (hj : j < i)
    (hgt : (j + 1) * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N) <
           (i - j) * (2 * i - 2 * j + 2 * N + 1)) :
    absLLt N i j (j + 1) := by
  unfold absLLt
  have ⟨h1, h2⟩ := step_ratio_identities N i j hj
  have hpos_num : 0 < numAbs N i j := Nat.mul_pos (choose_pos (Nat.le_of_lt hj)) (prodNum_pos N i j)
  have hpos_den : 0 < denAbs N j := prodDenAbs_pos N j
  have hpos_base : 0 < numAbs N i j * denAbs N j := Nat.mul_pos hpos_num hpos_den
  have hmul : numAbs N i j * denAbs N (j + 1) * (j + 1) <
              numAbs N i (j + 1) * denAbs N j * (j + 1) := by
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hgt hpos_base
  exact nat_lt_of_mul_lt_mul_right hmul

/-- Strict anti-monotonicity criterion: `|L(j + 1)| < |L(j)|` iff the step numerator is strictly
smaller than the step denominator. -/
theorem absLLt_step_rev_of_factor_lt (N i j : Nat) (hj : j < i)
    (hlt : (i - j) * (2 * i - 2 * j + 2 * N + 1) <
           (j + 1) * (if j < N then 2 * N - 2 * j - 1 else 2 * j + 1 - 2 * N)) :
    absLLt N i (j + 1) j := by
  unfold absLLt
  have ⟨h1, h2⟩ := step_ratio_identities N i j hj
  have hpos_num : 0 < numAbs N i j := Nat.mul_pos (choose_pos (Nat.le_of_lt hj)) (prodNum_pos N i j)
  have hpos_den : 0 < denAbs N j := prodDenAbs_pos N j
  have hpos_base : 0 < numAbs N i j * denAbs N j := Nat.mul_pos hpos_num hpos_den
  have hmul : numAbs N i (j + 1) * denAbs N j * (j + 1) <
              numAbs N i j * denAbs N (j + 1) * (j + 1) := by
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos_base
  exact nat_lt_of_mul_lt_mul_right hmul

/-! ### Universal Monotonicity, Refutation of `lem-conv2`, and Repaired Unique Peak -/

/-- The paper's claimed peak `j* = ⌊(i - 1 + N) / 2⌋`. -/
def paperPeak (N i : Nat) : Nat := (i - 1 + N) / 2

/-- The true unique peak `j_max = ⌊(i + 1 + N) / 2⌋ = j* + 1`. -/
def truePeak (N i : Nat) : Nat := (i + 1 + N) / 2

theorem truePeak_eq_succ_paperPeak (N i : Nat) (hi : 2 * N + 1 < i) :
    truePeak N i = paperPeak N i + 1 := by
  unfold truePeak paperPeak
  have hrew : i + 1 + N = (i - 1 + N) + 2 := by omega
  rw [hrew, Nat.add_div_right _ (by decide : 0 < 2)]

theorem truePeak_bounds (N i : Nat) (hi : 2 * N + 1 < i) :
    N < truePeak N i ∧ truePeak N i < i := by
  unfold truePeak
  have hmod := Nat.div_add_mod (i + 1 + N) 2
  have hrem : (i + 1 + N) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
  constructor <;> omega

/-- Strict increase for ALL `j < truePeak N i` (including `j = paperPeak N i`!). -/
theorem absL_strict_increase_before_peak (N i j : Nat) (hi : 2 * N + 1 < i)
    (hj : j < truePeak N i) :
    absLLt N i j (j + 1) := by
  have hjlt : j < i := by unfold truePeak at hj; omega
  apply absLLt_step_of_factor_gt N i j hjlt
  split
  · rename_i hjN
    -- j < N: both factors on RHS strictly dominate the corresponding factors on LHS.
    have hf1 : j + 1 < i - j := by omega
    have hf2 : 2 * N - 2 * j - 1 < 2 * i - 2 * j + 2 * N + 1 := by omega
    have hpos1 : 0 < j + 1 := by omega
    have hpos2 : 0 < 2 * i - 2 * j + 2 * N + 1 := by omega
    calc (j + 1) * (2 * N - 2 * j - 1)
        < (j + 1) * (2 * i - 2 * j + 2 * N + 1) := Nat.mul_lt_mul_of_pos_left hf2 hpos1
      _ < (i - j) * (2 * i - 2 * j + 2 * N + 1) := Nat.mul_lt_mul_of_pos_right hf1 hpos2
  · rename_i hjN
    -- N ≤ j < truePeak N i ↔ 4j ≤ 2i + 2N - 2 ↔ 2i + 2N - 1 - 4j ≥ 1.
    have h4j : 4 * j + 1 ≤ 2 * i + 2 * N - 1 := by unfold truePeak at hj; omega
    have hid := hypergeom_step_diff_exact (N : Int) (i : Int) (j : Int)
    have hpos_rhs : (0 : Int) < ((i : Int) + 1) * (2 * (i : Int) + 2 * (N : Int) - 1 - 4 * (j : Int)) := by
      apply Int.mul_pos <;> omega
    have hlt_int : ((j : Int) + 1) * (2 * (j : Int) + 1 - 2 * (N : Int)) <
                   ((i : Int) - (j : Int)) * (2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1) := by
      omega
    have hcast2 : (((i - j) * (2 * i - 2 * j + 2 * N + 1) : Nat) : Int) =
        ((i : Int) - (j : Int)) * (2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1) := by
      have h1 : j ≤ i := by omega
      have hsub1 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := Int.ofNat_sub h1
      have hsub2 : ((2 * i - 2 * j + 2 * N + 1 : Nat) : Int) =
          2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1 := by
        omega
      rw [Int.natCast_mul, hsub1, hsub2]
    have hcast1' : (((j + 1) * (2 * j + 1 - 2 * N) : Nat) : Int) =
        ((j : Int) + 1) * (2 * (j : Int) + 1 - 2 * (N : Int)) := by
      rw [Int.natCast_mul]
      have hsub : ((2 * j + 1 - 2 * N : Nat) : Int) = 2 * (j : Int) + 1 - 2 * (N : Int) := by omega
      have hadd : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hsub, hadd]
    have hlt_nat : (((j + 1) * (2 * j + 1 - 2 * N) : Nat) : Int) <
                   (((i - j) * (2 * i - 2 * j + 2 * N + 1) : Nat) : Int) := by
      rw [hcast1', hcast2]; exact hlt_int
    exact Int.ofNat_lt.mp hlt_nat

/-- Strict decrease for ALL `truePeak N i ≤ j < i`. -/
theorem absL_strict_decrease_after_peak (N i j : Nat) (_hi : 2 * N + 1 < i)
    (hj1 : truePeak N i ≤ j) (hj2 : j < i) :
    absLLt N i (j + 1) j := by
  apply absLLt_step_rev_of_factor_lt N i j hj2
  have hgeN : ¬ (j < N) := by unfold truePeak at hj1; omega
  simp only [hgeN, ↓reduceIte]
  have h4j : 2 * i + 2 * N ≤ 4 * j := by unfold truePeak at hj1; omega
  have hid := hypergeom_step_diff_exact (N : Int) (i : Int) (j : Int)
  have hneg_rhs : ((i : Int) + 1) * (2 * (i : Int) + 2 * (N : Int) - 1 - 4 * (j : Int)) < 0 := by
    have ha : (0 : Int) < (i : Int) + 1 := by omega
    have hb : 2 * (i : Int) + 2 * (N : Int) - 1 - 4 * (j : Int) < 0 := by omega
    have hpos : 0 < ((i : Int) + 1) * (-(2 * (i : Int) + 2 * (N : Int) - 1 - 4 * (j : Int))) :=
      Int.mul_pos ha (by omega)
    rw [Int.mul_neg] at hpos
    omega
  have hlt_int : ((i : Int) - (j : Int)) * (2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1) <
                 ((j : Int) + 1) * (2 * (j : Int) + 1 - 2 * (N : Int)) := by
    omega
  have hcast1 : (((j + 1) * (2 * j + 1 - 2 * N) : Nat) : Int) =
      ((j : Int) + 1) * (2 * (j : Int) + 1 - 2 * (N : Int)) := by
    rw [Int.natCast_mul]
    have hsub : ((2 * j + 1 - 2 * N : Nat) : Int) = 2 * (j : Int) + 1 - 2 * (N : Int) := by omega
    have hadd : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    rw [hsub, hadd]
  have hcast2 : (((i - j) * (2 * i - 2 * j + 2 * N + 1) : Nat) : Int) =
      ((i : Int) - (j : Int)) * (2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1) := by
    rw [Int.natCast_mul]
    have hsub1 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := Int.ofNat_sub (by omega)
    have hsub2 : ((2 * i - 2 * j + 2 * N + 1 : Nat) : Int) =
        2 * (i : Int) - 2 * (j : Int) + 2 * (N : Int) + 1 := by omega
    rw [hsub1, hsub2]
  have hlt_nat : (((i - j) * (2 * i - 2 * j + 2 * N + 1) : Nat) : Int) <
                 (((j + 1) * (2 * j + 1 - 2 * N) : Nat) : Int) := by
    rw [hcast1, hcast2]; exact hlt_int
  exact Int.ofNat_lt.mp hlt_nat

/-- **Headline Theorem 4.1 (`ERR-04` Universal Refutation)**:
Lemma `lem-conv2` of `arXiv:2207.09757` fails for **100% of admissible `(N, i)`** (`2N + 1 < i`),
with `j* + 1 ≤ i` and `|L(j*)| < |L(j* + 1)|` strictly everywhere! -/
theorem lem_conv2_universal_refutation :
    ∀ N i : Nat, 2 * N + 1 < i →
      paperPeak N i + 1 ≤ i ∧ absLLt N i (paperPeak N i) (paperPeak N i + 1) := by
  intro N i hi
  have htp := truePeak_eq_succ_paperPeak N i hi
  have hbd := truePeak_bounds N i hi
  refine ⟨by omega, ?_⟩
  exact absL_strict_increase_before_peak N i (paperPeak N i) hi (by omega)

private theorem strict_inc_chain (N i : Nat) (hi : 2 * N + 1 < i) :
    ∀ d j : Nat, j + d + 1 ≤ truePeak N i → absLLt N i j (j + d + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    exact absL_strict_increase_before_peak N i j hi (by omega)
  | succ d ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := absL_strict_increase_before_peak N i (j + d + 1) hi (by omega)
    exact absLLt_trans h1 h2

private theorem strict_dec_chain (N i : Nat) (hi : 2 * N + 1 < i) :
    ∀ d j : Nat, truePeak N i ≤ j → j + d + 1 ≤ i → absLLt N i (j + d + 1) j := by
  intro d
  induction d with
  | zero =>
    intro j hj1 hj2
    exact absL_strict_decrease_after_peak N i j hi hj1 (by omega)
  | succ d ih =>
    intro j hj1 hj2
    have h1 := absL_strict_decrease_after_peak N i (j + d + 1) hi (by omega) (by omega)
    have h2 := ih j hj1 (by omega)
    exact absLLt_trans h1 h2

/-- **Headline Theorem 4.2 (Complete Repaired Theorem for `arXiv:2207.09757` `lem-conv2`)**:
For EVERY `N, i : Nat` with `2N + 1 < i`, `j_max = truePeak N i = (i + 1 + N) / 2` satisfies
`j_max ≤ i` and is the **strict unique global maximizer** of `|L(N + 1/2, i, j)|` over `0 ≤ j ≤ i`:
`|L(j)| ≤ |L(j_max)|` for all `j ≤ i`, and `|L(j)| < |L(j_max)|` for all `j ≤ i` with `j ≠ j_max`. -/
theorem lem_conv2_repaired_unique_global_peak :
    ∀ N i : Nat, 2 * N + 1 < i →
      truePeak N i ≤ i ∧
      (∀ j : Nat, j ≤ i → absLLe N i j (truePeak N i)) ∧
      (∀ j : Nat, j ≤ i → j ≠ truePeak N i → absLLt N i j (truePeak N i)) := by
  intro N i hi
  have hbd := truePeak_bounds N i hi
  have hstrict : ∀ j : Nat, j ≤ i → j ≠ truePeak N i → absLLt N i j (truePeak N i) := by
    intro j hji hne
    match (inferInstance : Decidable (j < truePeak N i)) with
    | isTrue hlt =>
      have hch := strict_inc_chain N i hi (truePeak N i - j - 1) j (by omega)
      have heq : j + (truePeak N i - j - 1) + 1 = truePeak N i := by omega
      rw [heq] at hch
      exact hch
    | isFalse hge =>
      have hch := strict_dec_chain N i hi (j - truePeak N i - 1) (truePeak N i) (Nat.le_refl _) (by omega)
      have heq : truePeak N i + (j - truePeak N i - 1) + 1 = j := by omega
      rw [heq] at hch
      exact hch
  refine ⟨by omega, ?_, hstrict⟩
  intro j hji
  match (inferInstance : Decidable (j = truePeak N i)) with
  | isTrue hEq =>
    subst hEq; exact absLLe_refl N i _
  | isFalse hne =>
    exact absLLe_of_lt (hstrict j hji hne)

/-- Exact numerical cross-check matching `arXiv:2207.09757` & LTS PR #207018:
At `N = 1, i = 4`, `paperPeak 1 4 = 2`, `truePeak 1 4 = 3`,
`L(3/2, 4, 2) = -594`, `L(3/2, 4, 3) = -924`, and `594 < 924`. -/
theorem lem_conv2_concrete_n1_i4_exact :
    paperPeak 1 4 = 2 ∧
    truePeak 1 4 = 3 ∧
    eqQ (signedLQ 1 4 2) (ofInt (-594)) ∧
    eqQ (signedLQ 1 4 3) (ofInt (-924)) ∧
    absLLt 1 4 2 3 := by
  decide

end LtsEpistemic.Link4
