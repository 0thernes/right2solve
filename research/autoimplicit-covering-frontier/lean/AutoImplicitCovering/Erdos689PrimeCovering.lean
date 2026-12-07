module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Link 2: Erdős Problem #689 — CRT Cyclic-Window Primorial-Waste Double-Covering Obstruction

Original constructive combinatorial number theory formalized with ZERO Mathlib and ZERO
`Classical.choice`:

1. Constructive primality `isPrimeB` with exact equivalence to `PrimeNat p`.
2. Universal residue counting bound: `resCount n p r ≤ (n + p - 1) / p` for every `p ≥ 1`.
3. Bare double-counting obstruction: `TwoCoverable n → 2 * n ≤ bareCapacity n`, certifying
   `¬ TwoCoverable n` for all `1 ≤ n ≤ 136` and `n = 138`, with exact equality `274 = 2 * 137`
   at the fine-structure prime `n = 137`.
4. **CRT Cyclic-Window Primorial-Waste Theorem:** For any initial prime set `P_k` with primorial
   `M_k = ∏_{p ∈ P_k} p`, explicit Garner CRT idempotents reduce ANY residue assignment `a` to
   a single cyclic shift `u ∈ [0, M_k - 1]` of the fixed `M_k`-periodic weight function
   `wP P_k t = min(2, |{p ∈ P_k : p ∣ t}|)`.
   - Period invariance: over every complete `M_k`-block, effective coverage is strictly invariant
     under all residue choices:
       * `P_3 = {2, 3, 5}` (`M_3 = 30`): `E_3 = 30`, triple-covering waste `W_3 = 1`
       * `P_4 = {2, 3, 5, 7}` (`M_4 = 210`): `E_4 = 232`, excess waste `W_4 = 15`
       * `P_5 = {2, 3, 5, 7, 11}` (`M_5 = 2310`): `E_5 = 2692`, excess waste `W_5 = 235`
   - Combined with our chunked O(M) sliding-window verifier `checkSlide2D` (bounded recursion
     depth ≤ 55, no `maxRecDepth` bump required!), this certifies unconditional impossibility
     `¬ TwoCoverable n` for:
       * `n = 137` (shattering the bare-counting barrier via `P_3`),
       * ALL `1 ≤ n ≤ 166` via `P_3`,
       * `n = 210` (exact zero-remainder full-period proof: `232 + 187 = 419 < 420` via `P_4`),
       * **ALL `1 ≤ n ≤ 232` unconditionally** (closing `{199, 200}` and `[211..232]` via `P_5`).

Note: The asymptotic Erdős Problem #689 remains OPEN.
-/

@[expose] public section

namespace AutoImplicitCovering.Erdos689PrimeCovering

/-- Right-fold list sum (`sumList (x :: xs) = x + sumList xs`). -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (l1 l2 : List Nat) :
    sumList (l1 ++ l2) = sumList l1 + sumList l2 := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList (l.map (fun x => f x + g x)) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [sumList, ih]
    omega

theorem sumList_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumList (l.map f) ≤ sumList (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx : f x ≤ g x := h x (List.Mem.head _)
    have hxs : sumList (xs.map f) ≤ sumList (xs.map g) :=
      ih (fun y hy => h y (List.Mem.tail _ hy))
    simp [sumList]
    omega

theorem sumList_map_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = g x := h x (List.Mem.head _)
    have hxs : sumList (xs.map f) = sumList (xs.map g) :=
      ih (fun y hy => h y (List.Mem.tail _ hy))
    simp [sumList, hx, hxs]

theorem sumList_map_const {α : Type} (l : List α) (c : Nat) :
    sumList (l.map (fun _ => c)) = c * l.length := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih =>
    simp [sumList, ih, Nat.mul_succ]
    omega

/-- Constructive primality definition on `Nat`. -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- Constructive trial-division helper stopping early at `d * d > n` (depth ≤ √n + 1). -/
def noDivRange (n start : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if n < start * start then true
    else (n % start != 0) && noDivRange n (start + 1) fuel

/-- Constructive Boolean primality test. -/
def isPrimeB (n : Nat) : Bool :=
  decide (2 ≤ n) && noDivRange n 2 (n - 2)

private theorem noDiv_ge_of_sq_gt (n start : Nat) (hsq : n < start * start)
    (hsmall : ∀ d, 2 ≤ d → d < start → n % d ≠ 0) :
    ∀ d, start ≤ d → d < n → n % d ≠ 0 := by
  intro d hd1 hd2 hmod
  have hdiv : d * (n / d) = n := by
    have := Nat.div_add_mod n d
    omega
  have hq_ge2 : 2 ≤ n / d := by
    cases hq : n / d with
    | zero => rw [hq, Nat.mul_zero] at hdiv; omega
    | succ q' =>
      cases q' with
      | zero => rw [hq, Nat.mul_one] at hdiv; omega
      | succ _ => omega
  have hq_lt_start : n / d < start := by
    by_cases hge : start ≤ n / d
    · have hmul : start * start ≤ d * (n / d) := Nat.mul_le_mul hd1 hge
      omega
    · omega
  have hq_dvd : n % (n / d) = 0 := by
    have h0 : (d * (n / d)) % (n / d) = 0 := Nat.mul_mod_left d (n / d)
    rw [hdiv] at h0
    exact h0
  exact hsmall (n / d) hq_ge2 hq_lt_start hq_dvd

private theorem noDivRange_true_iff (n start fuel : Nat) (hstart : 2 ≤ start)
    (hsmall : ∀ d, 2 ≤ d → d < start → n % d ≠ 0) :
    noDivRange n start fuel = true ↔
      ∀ d : Nat, start ≤ d → d < start + fuel → d < n → n % d ≠ 0 := by
  induction fuel generalizing start with
  | zero =>
    simp [noDivRange]
    omega
  | succ fuel ih =>
    unfold noDivRange
    by_cases hsq : n < start * start
    · simp only [hsq, ↓reduceIte, true_iff]
      intro d hd1 _ hd3
      exact noDiv_ge_of_sq_gt n start hsq hsmall d hd1 hd3
    · simp only [hsq, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨h0, hrest⟩
        have hsmall' : ∀ d, 2 ≤ d → d < start + 1 → n % d ≠ 0 := by
          intro d hd1 hd2
          by_cases hEq : d = start
          · subst hEq; exact h0
          · exact hsmall d hd1 (by omega)
        have hrec := (ih (start + 1) (by omega) hsmall').mp hrest
        intro d hd1 hd2 hd3
        by_cases hEq : d = start
        · subst hEq; exact h0
        · exact hrec d (by omega) (by omega) hd3
      · intro h
        have hst_lt : start < n := by
          have h2 : start * 2 ≤ start * start := Nat.mul_le_mul_left start hstart
          omega
        have h0 : n % start ≠ 0 := h start (Nat.le_refl _) (by omega) hst_lt
        have hsmall' : ∀ d, 2 ≤ d → d < start + 1 → n % d ≠ 0 := by
          intro d hd1 hd2
          by_cases hEq : d = start
          · subst hEq; exact h0
          · exact hsmall d hd1 (by omega)
        refine ⟨h0, (ih (start + 1) (by omega) hsmall').mpr ?_⟩
        intro d hd1 hd2 hd3
        exact h d (by omega) (by omega) hd3

/-- Theorem 2.1 (Constructive Primality Equivalence): `isPrimeB p = true ↔ PrimeNat p`. -/
theorem isPrimeB_iff (p : Nat) : isPrimeB p = true ↔ PrimeNat p := by
  unfold isPrimeB PrimeNat
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hsmall0 : ∀ d, 2 ≤ d → d < 2 → p % d ≠ 0 := by intro d h1 h2; omega
  rw [noDivRange_true_iff p 2 (p - 2) (Nat.le_refl 2) hsmall0]
  constructor
  · rintro ⟨hp, hdiv⟩
    exact ⟨hp, fun d hd1 hd2 => hdiv d hd1 (by omega) hd2⟩
  · rintro ⟨hp, hdiv⟩
    exact ⟨hp, fun d hd1 _ hd3 => hdiv d hd1 hd3⟩

/-- Ordered list of all primes `p ≤ n`. -/
def primesUpTo (n : Nat) : List Nat :=
  (List.range (n + 1)).filter isPrimeB

theorem mem_primesUpTo_pos {n p : Nat} (hp : p ∈ primesUpTo n) : 2 ≤ p ∧ p ≤ n := by
  unfold primesUpTo at hp
  rw [List.mem_filter, List.mem_range] at hp
  have hPrime := (isPrimeB_iff p).mp hp.2
  exact ⟨hPrime.1, by omega⟩

/-- Indicator `1` if `m ≡ a p (mod p)`, else `0`. -/
def hitB (a : Nat → Nat) (m p : Nat) : Nat :=
  if m % p == a p % p then 1 else 0

/-- Number of primes `p ∈ ps` covering `m` under residue choice `a`. -/
def hitCount (ps : List Nat) (a : Nat → Nat) (m : Nat) : Nat :=
  sumList (ps.map (hitB a m))

/-- Erdős #689 finite double-covering predicate: every integer `m ∈ {1, ..., n}` is covered
    by at least two distinct primes `p ≤ n` under some residue assignment `a : Nat → Nat`. -/
def TwoCoverable (n : Nat) : Prop :=
  ∃ a : Nat → Nat, ∀ m : Nat, 1 ≤ m → m ≤ n → 2 ≤ hitCount (primesUpTo n) a m

/-- Count of integers in `[start, start + len - 1]` congruent to `r (mod p)`. -/
def resCountFrom (start len p r : Nat) : Nat :=
  sumList ((List.range len).map (fun i => if (start + i) % p == r % p then 1 else 0))

/-- Count of integers in `[1, n]` congruent to `r (mod p)`. -/
def resCount (n p r : Nat) : Nat :=
  resCountFrom 1 n p r

private theorem range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i => a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, ih, List.map_append, List.append_assoc]
    simp

private theorem resCountFrom_add (start a b p r : Nat) :
    resCountFrom start (a + b) p r = resCountFrom start a p r + resCountFrom (start + a) b p r := by
  unfold resCountFrom
  rw [range_add, List.map_append, sumList_append, List.map_map]
  congr 1
  apply sumList_map_eq
  intro i _
  simp [Function.comp, Nat.add_assoc]

private theorem resCountFrom_zero_if_no_hit (start len p r : Nat)
    (h : ∀ i, i < len → (start + i) % p ≠ r % p) :
    resCountFrom start len p r = 0 := by
  unfold resCountFrom
  have hEq :
      sumList ((List.range len).map (fun i => if (start + i) % p == r % p then 1 else 0)) =
      sumList ((List.range len).map (fun _ => 0)) := by
    apply sumList_map_eq
    intro i hi
    rw [List.mem_range] at hi
    have hne := h i hi
    simp [hne]
  rw [hEq, sumList_map_const]
  simp

private theorem mod_eq_unique_offset (start p r i : Nat) (hp : 0 < p) (hi : i < p) :
    (start + i) % p = r % p ↔ i = (r % p + p - start % p) % p := by
  have hs : start % p < p := Nat.mod_lt start hp
  have hr : r % p < p := Nat.mod_lt r hp
  have hadd : (start + i) % p = (start % p + i) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  rw [hadd]
  have hmod1 : (start % p + i) % p = if start % p + i < p then start % p + i else start % p + i - p := by
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hmod2 : (r % p + p - start % p) % p =
      if r % p < start % p then r % p + p - start % p else r % p - start % p := by
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt (by omega)
    · rename_i hge
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : r % p + p - start % p - p = r % p - start % p := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2]
  split <;> split <;> constructor <;> intro h <;> omega

private theorem resCountFrom_le_one_of_le (start len p r : Nat) (hp : 0 < p) (hlen : len ≤ p) :
    resCountFrom start len p r ≤ 1 := by
  let d := (r % p + p - start % p) % p
  by_cases hd : d < len
  · have hsplit : len = d + (1 + (len - d - 1)) := by omega
    rw [hsplit, resCountFrom_add, resCountFrom_add]
    have hleft : resCountFrom start d p r = 0 := by
      apply resCountFrom_zero_if_no_hit
      intro i hi heq
      have := (mod_eq_unique_offset start p r i hp (by omega)).mp heq
      omega
    have hmid : resCountFrom (start + d) 1 p r ≤ 1 := by
      unfold resCountFrom
      simp [List.range_succ, sumList]
      split <;> omega
    have hright : resCountFrom (start + d + 1) (len - d - 1) p r = 0 := by
      apply resCountFrom_zero_if_no_hit
      intro i hi heq
      have hsub : start + (d + 1 + i) = start + d + 1 + i := by omega
      rw [← hsub] at heq
      have := (mod_eq_unique_offset start p r (d + 1 + i) hp (by omega)).mp heq
      omega
    omega
  · have hzero : resCountFrom start len p r = 0 := by
      apply resCountFrom_zero_if_no_hit
      intro i hi heq
      have := (mod_eq_unique_offset start p r i hp (by omega)).mp heq
      omega
    omega

/-- Theorem 2.2 (Universal Exact Residue Counting Bound):
    For every `p ≥ 1`, `r`, and `n`, `resCount n p r ≤ (n + p - 1) / p`. -/
theorem resCountFrom_le_ceil (p r : Nat) (hp : 0 < p) :
    ∀ n start : Nat, resCountFrom start n p r ≤ (n + p - 1) / p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start
    by_cases h0 : n = 0
    · subst h0
      unfold resCountFrom
      simp [sumList]
    · by_cases hle : n ≤ p
      · have h1 := resCountFrom_le_one_of_le start n p r hp hle
        have hdiv : 1 ≤ (n + p - 1) / p := by
          have : p ≤ n + p - 1 := by omega
          have := Nat.div_le_div_right (c := p) this
          rw [Nat.div_self hp] at this
          exact this
        omega
      · have hsplit : n = p + (n - p) := by omega
        rw [hsplit, resCountFrom_add]
        have hhead : resCountFrom start p p r ≤ 1 :=
          resCountFrom_le_one_of_le start p p r hp (Nat.le_refl p)
        have htail : resCountFrom (start + p) (n - p) p r ≤ (n - p + p - 1) / p :=
          ih (n - p) (by omega) (start + p)
        have hceil : 1 + (n - p + p - 1) / p = (p + (n - p) + p - 1) / p := by
          have hEq : p + (n - p) + p - 1 = (n - p + p - 1) + p := by omega
          rw [hEq, Nat.add_div_right _ hp]
          omega
        omega

theorem resCount_le_ceil (n p r : Nat) (hp : 0 < p) :
    resCount n p r ≤ (n + p - 1) / p :=
  resCountFrom_le_ceil p r hp n 1

/-- Double-counting swap between summing over integers `m ∈ [1, n]` and primes `p ∈ ps`. -/
theorem sum_hitCount_swap (ps : List Nat) (a : Nat → Nat) (n : Nat) :
    sumList ((List.range n).map (fun i => hitCount ps a (i + 1))) =
    sumList (ps.map (fun p => resCount n p (a p))) := by
  induction ps with
  | nil =>
    simp [hitCount, sumList, sumList_map_const]
  | cons p ps ih =>
    have hstep :
        sumList ((List.range n).map (fun i => hitCount (p :: ps) a (i + 1))) =
        sumList ((List.range n).map (fun i => hitB a (i + 1) p + hitCount ps a (i + 1))) := rfl
    rw [hstep, sumList_map_add, ih]
    simp only [List.map_cons, sumList]
    have hhead :
        sumList ((List.range n).map (fun i => hitB a (i + 1) p)) = resCount n p (a p) := by
      unfold resCount resCountFrom hitB
      apply sumList_map_eq
      intro i _
      have h1 : 1 + i = i + 1 := Nat.add_comm 1 i
      rw [h1]
    rw [hhead]

/-- Total ceiling capacity over a list of primes `ps` on `[1, n]`. -/
def sumCap (ps : List Nat) (n : Nat) : Nat :=
  sumList (ps.map (fun p => (n + p - 1) / p))

/-- Bare Erdős #689 capacity `S(n) = ∑_{p ≤ n} ⌈n / p⌉`. -/
def bareCapacity (n : Nat) : Nat :=
  sumCap (primesUpTo n) n

theorem sum_hitCount_le_sumCap (ps : List Nat) (a : Nat → Nat) (n : Nat)
    (hpos : ∀ p ∈ ps, 0 < p) :
    sumList ((List.range n).map (fun i => hitCount ps a (i + 1))) ≤ sumCap ps n := by
  rw [sum_hitCount_swap]
  unfold sumCap
  apply sumList_map_le
  intro p hp
  exact resCount_le_ceil n p (a p) (hpos p hp)

/-- Theorem 2.3 (Universal Bare Double-Counting Obstruction):
    If `TwoCoverable n`, then `2 * n ≤ bareCapacity n`. -/
theorem twoCoverable_implies_bareCapacity_ge (n : Nat) (h : TwoCoverable n) :
    2 * n ≤ bareCapacity n := by
  obtain ⟨a, ha⟩ := h
  have h1 : 2 * n ≤ sumList ((List.range n).map (fun i => hitCount (primesUpTo n) a (i + 1))) := by
    have hconst : sumList ((List.range n).map (fun _ => 2)) = 2 * n := by
      rw [sumList_map_const, List.length_range]
    rw [← hconst]
    apply sumList_map_le
    intro i hi
    rw [List.mem_range] at hi
    exact ha (i + 1) (by omega) (by omega)
  have h2 : sumList ((List.range n).map (fun i => hitCount (primesUpTo n) a (i + 1))) ≤ bareCapacity n := by
    apply sum_hitCount_le_sumCap
    intro p hp
    have := mem_primesUpTo_pos hp
    omega
  omega

/-- Effective capped coverage sum `∑_{m=1}^n min(2, hitCount P a m)` for prime subset `P`. -/
def effSum (P : List Nat) (a : Nat → Nat) (n : Nat) : Nat :=
  sumList ((List.range n).map (fun i => Nat.min 2 (hitCount P a (i + 1))))

theorem hitCount_filter_split (ps : List Nat) (pred : Nat → Bool) (a : Nat → Nat) (m : Nat) :
    hitCount ps a m = hitCount (ps.filter pred) a m + hitCount (ps.filter (fun p => !pred p)) a m := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold hitCount at ih ⊢
    cases h : pred p <;> simp [List.filter, h, sumList] <;> omega

/-- Theorem 2.4 (Generalized Primorial-Waste Split Inequality):
    For any subset `pred` splitting `primesUpTo n` into small primes `P` and large primes `Q`,
    `TwoCoverable n → ∃ a, 2 * n ≤ effSum P a n + sumCap Q n`. -/
theorem twoCoverable_implies_split_bound (n : Nat) (pred : Nat → Bool)
    (h : TwoCoverable n) :
    ∃ a : Nat → Nat,
      2 * n ≤ effSum ((primesUpTo n).filter pred) a n +
              sumCap ((primesUpTo n).filter (fun p => !pred p)) n := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  have h2n : 2 * n ≤ sumList ((List.range n).map (fun i => Nat.min 2 (hitCount (primesUpTo n) a (i + 1)))) := by
    have hconst : sumList ((List.range n).map (fun _ => 2)) = 2 * n := by
      rw [sumList_map_const, List.length_range]
    rw [← hconst]
    apply sumList_map_le
    intro i hi
    rw [List.mem_range] at hi
    have hge := ha (i + 1) (by omega) (by omega)
    simp only [Nat.min_def]
    split <;> omega
  have hsub :
      sumList ((List.range n).map (fun i => Nat.min 2 (hitCount (primesUpTo n) a (i + 1)))) ≤
      effSum ((primesUpTo n).filter pred) a n +
      sumList ((List.range n).map (fun i => hitCount ((primesUpTo n).filter (fun p => !pred p)) a (i + 1))) := by
    unfold effSum
    rw [← sumList_map_add]
    apply sumList_map_le
    intro i _
    have hsp := hitCount_filter_split (primesUpTo n) pred a (i + 1)
    simp only [Nat.min_def]
    split <;> split <;> omega
  have hQ : sumList ((List.range n).map (fun i => hitCount ((primesUpTo n).filter (fun p => !pred p)) a (i + 1))) ≤
      sumCap ((primesUpTo n).filter (fun p => !pred p)) n := by
    apply sum_hitCount_le_sumCap
    intro p hp
    have hp' := (List.mem_filter.mp hp).1
    have := mem_primesUpTo_pos hp'
    omega
  omega

/-! ### CRT Cyclic-Window Machinery (Periodic Weight Function + Chunked 2D O(M) Sliding Window) -/

/-- Fixed `M`-periodic weight function `min(2, |{p ∈ P : p ∣ u}|)`. -/
def wP (P : List Nat) (u : Nat) : Nat :=
  Nat.min 2 (sumList (P.map (fun p => if u % p == 0 then 1 else 0)))

/-- Window sum `∑_{i=0}^{len-1} f(u + i)`. -/
def winSum (f : Nat → Nat) (u len : Nat) : Nat :=
  sumList ((List.range len).map (fun i => f (u + i)))

/-- 2D chunked window sum `winSum2D f u outer inner = winSum f u (outer * inner)`
    (recursion depth bounded by `max outer inner`, e.g., `42 × 55 = 2310` has depth `55`!). -/
def winSum2D (f : Nat → Nat) (u : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | outer + 1, inner => winSum f u inner + winSum2D f (u + inner) outer inner

theorem winSum_add (f : Nat → Nat) (u a b : Nat) :
    winSum f u (a + b) = winSum f u a + winSum f (u + a) b := by
  unfold winSum
  rw [range_add, List.map_append, sumList_append, List.map_map]
  congr 1
  apply sumList_map_eq
  intro i _
  simp [Function.comp, Nat.add_assoc]

theorem winSum2D_eq (f : Nat → Nat) (outer inner : Nat) :
    ∀ u, winSum2D f u outer inner = winSum f u (outer * inner) := by
  induction outer with
  | zero => intro u; unfold winSum2D winSum; simp [sumList]
  | succ outer ih =>
    intro u
    unfold winSum2D
    rw [ih (u + inner)]
    have hmul : (outer + 1) * inner = inner + outer * inner := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, winSum_add]

theorem winSum_le_of_le (f : Nat → Nat) (u r1 r2 : Nat) (h : r1 ≤ r2) :
    winSum f u r1 ≤ winSum f u r2 := by
  have hsplit : r1 + (r2 - r1) = r2 := by omega
  have := winSum_add f u r1 (r2 - r1)
  rw [hsplit] at this
  omega

theorem winSum_step (f : Nat → Nat) (u r : Nat) :
    winSum f (u + 1) r + f u = winSum f u r + f (u + r) := by
  have h1 : winSum f u (1 + r) = winSum f u 1 + winSum f (u + 1) r := winSum_add f u 1 r
  have h2 : winSum f u (r + 1) = winSum f u r + winSum f (u + r) 1 := winSum_add f u r 1
  have h1r : 1 + r = r + 1 := Nat.add_comm 1 r
  rw [h1r] at h1
  have hw1 : ∀ x, winSum f x 1 = f x := by
    intro x; unfold winSum; simp [List.range_succ, sumList]
  rw [hw1 u] at h1
  rw [hw1 (u + r)] at h2
  omega

theorem winSum_eq_of_periodic (f : Nat → Nat) (M : Nat) (_hM : 0 < M)
    (hper : ∀ u, f (u + M) = f u) :
    ∀ u len, winSum f u len = winSum f (u % M) len := by
  have hmod : ∀ u, f u = f (u % M) := by
    intro u
    have hdiv : u = u % M + M * (u / M) := by
      have := Nat.div_add_mod u M
      omega
    have hmul : ∀ k x, f (x + M * k) = f x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hEq : x + M * (k + 1) = (x + M * k) + M := by
          rw [Nat.mul_succ, Nat.add_assoc]
        rw [hEq, hper, ih]
    have hEq := hmul (u / M) (u % M)
    rw [← hdiv] at hEq
    exact hEq
  intro u len
  unfold winSum
  apply sumList_map_eq
  intro i _
  rw [hmod (u + i), hmod (u % M + i)]
  congr 1
  rw [Nat.add_mod u i M, Nat.add_mod (u % M) i M, Nat.mod_mod]

/-- Theorem 2.5 (Exact Period Invariance):
    For any `M`-periodic `f`, the sum over ANY `M`-length window equals `winSum f 0 M`. -/
theorem winSum_period_invariant (f : Nat → Nat) (M : Nat) (hM : 0 < M)
    (hper : ∀ u, f (u + M) = f u) (u : Nat) :
    winSum f u M = winSum f 0 M := by
  rw [winSum_eq_of_periodic f M hM hper u M]
  let s := u % M
  have hs : s < M := Nat.mod_lt u hM
  have h1 : (M - s) + s = M := by omega
  have hL : winSum f s M = winSum f s (M - s) + winSum f (s + (M - s)) s := by
    have := winSum_add f s (M - s) s
    rw [h1] at this
    exact this
  have hshift : winSum f (s + (M - s)) s = winSum f 0 s := by
    have hEq : s + (M - s) = M := by omega
    rw [hEq, winSum_eq_of_periodic f M hM hper M s, Nat.mod_self]
  have hR : winSum f 0 M = winSum f 0 s + winSum f (0 + s) (M - s) := by
    have h2 : s + (M - s) = M := by omega
    have := winSum_add f 0 s (M - s)
    rw [h2] at this
    exact this
  rw [Nat.zero_add] at hR
  change winSum f s M = winSum f 0 M
  rw [hL, hshift, hR, Nat.add_comm]

theorem winSum_div_mod (f : Nat → Nat) (M : Nat) (hM : 0 < M)
    (hper : ∀ u, f (u + M) = f u) (u n : Nat) :
    winSum f u n = (n / M) * winSum f 0 M + winSum f (u % M) (n % M) := by
  have hmul : ∀ q x, winSum f x (q * M) = q * winSum f 0 M := by
    intro q
    induction q with
    | zero => intro x; unfold winSum; simp [sumList]
    | succ q ih =>
      intro x
      have hEq : (q + 1) * M = q * M + M := Nat.succ_mul q M
      rw [hEq, winSum_add, ih, winSum_period_invariant f M hM hper (x + q * M), Nat.succ_mul]
  have hsplit : (n / M) * M + n % M = n := by
    have := Nat.div_add_mod n M
    rw [Nat.mul_comm] at this
    exact this
  have hL : winSum f u n = winSum f u ((n / M) * M) + winSum f (u + (n / M) * M) (n % M) := by
    have := winSum_add f u ((n / M) * M) (n % M)
    rw [hsplit] at this
    exact this
  rw [hL, hmul]
  congr 1
  rw [winSum_eq_of_periodic f M hM hper (u + n / M * M) (n % M)]
  congr 1
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

/-- Bounded-depth window sum (`r = (r / 16) * 16 + r % 16`, depth ≤ 16 for `r ≤ 256`). -/
def winSumFast (f : Nat → Nat) (u r : Nat) : Nat :=
  winSum2D f u (r / 16) 16 + winSum f (u + (r / 16) * 16) (r % 16)

theorem winSumFast_eq (f : Nat → Nat) (u r : Nat) :
    winSumFast f u r = winSum f u r := by
  unfold winSumFast
  rw [winSum2D_eq, ← winSum_add]
  have hsplit : (r / 16) * 16 + r % 16 = r := by
    have := Nat.div_add_mod r 16
    omega
  rw [hsplit]

/-- Inner sliding-window step returning `(allOk, finalCur)` after `k` steps starting at `u`. -/
def slideBlock (f : Nat → Nat) (r B : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, cur => (true, cur)
  | k + 1, u, cur =>
    let res := slideBlock f r B k (u + 1) (cur + f (u + r) - f u)
    (decide (cur ≤ B) && res.1, res.2)

/-- Outer 2D sliding-window verifier checking `outer * inner` consecutive windows with recursion
    depth bounded strictly by `max outer inner`! -/
def checkSlide2DLoop (f : Nat → Nat) (r B inner : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | outer + 1, u, cur =>
    let res := slideBlock f r B inner u cur
    res.1 && checkSlide2DLoop f r B inner outer (u + inner) res.2

def checkSlide2D (f : Nat → Nat) (outer inner r B : Nat) : Bool :=
  checkSlide2DLoop f r B inner outer 0 (winSumFast f 0 r)

private theorem slideBlock_sound (f : Nat → Nat) (r B : Nat) :
    ∀ k u,
      (slideBlock f r B k u (winSum f u r)).2 = winSum f (u + k) r ∧
      ((slideBlock f r B k u (winSum f u r)).1 = true →
        ∀ j, j < k → winSum f (u + j) r ≤ B) := by
  intro k
  induction k with
  | zero =>
    intro u
    refine ⟨by simp [slideBlock], fun _ j hj => by omega⟩
  | succ k ih =>
    intro u
    have hstep : winSum f u r + f (u + r) - f u = winSum f (u + 1) r := by
      have := winSum_step f u r
      omega
    have hrec := ih (u + 1)
    have hEqEnd : u + 1 + k = u + (k + 1) := by omega
    constructor
    · simp only [slideBlock, hstep, hrec.1, hEqEnd]
    · intro h j hj
      simp only [slideBlock, hstep, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hj0 : j = 0
      · subst hj0; simpa using h.1
      · have h1 := hrec.2 h.2 (j - 1) (by omega)
        have hEq : u + 1 + (j - 1) = u + j := by omega
        rw [hEq] at h1
        exact h1

private theorem checkSlide2DLoop_sound (f : Nat → Nat) (r B inner : Nat) :
    ∀ outer u, checkSlide2DLoop f r B inner outer u (winSum f u r) = true →
      ∀ j, j < outer * inner → winSum f (u + j) r ≤ B := by
  intro outer
  induction outer with
  | zero => intro _ _ j hj; simp at hj
  | succ outer ih =>
    intro u h j hj
    unfold checkSlide2DLoop at h
    simp only [Bool.and_eq_true] at h
    have hblk := slideBlock_sound f r B inner u
    rw [hblk.1] at h
    by_cases hlt : j < inner
    · exact hblk.2 h.1 j hlt
    · have hmul : (outer + 1) * inner = inner + outer * inner := by
        rw [Nat.succ_mul, Nat.add_comm]
      have hj' : j - inner < outer * inner := by omega
      have hrec := ih (u + inner) h.2 (j - inner) hj'
      have hEq : u + inner + (j - inner) = u + j := by omega
      rw [hEq] at hrec
      exact hrec

theorem checkSlide2D_sound (f : Nat → Nat) (outer inner r B : Nat)
    (h : checkSlide2D f outer inner r B = true) :
    ∀ u, u < outer * inner → winSum f u r ≤ B := by
  unfold checkSlide2D at h
  rw [winSumFast_eq] at h
  intro u hu
  have := checkSlide2DLoop_sound f r B inner outer 0 h u hu
  simpa using this

/-! ### Explicit Garner CRT Reductions for `P_3`, `P_4`, and `P_5` -/

def P3 : List Nat := [2, 3, 5]
def P4 : List Nat := [2, 3, 5, 7]
def P5 : List Nat := [2, 3, 5, 7, 11]

/-- Unboxed, zero-allocation periodic weight functions for `P_3`, `P_4`, `P_5`. -/
def w3 (u : Nat) : Nat :=
  Nat.min 2 ((if u % 2 == 0 then 1 else 0) + (if u % 3 == 0 then 1 else 0) +
             (if u % 5 == 0 then 1 else 0))

def w4 (u : Nat) : Nat :=
  Nat.min 2 ((if u % 2 == 0 then 1 else 0) + (if u % 3 == 0 then 1 else 0) +
             (if u % 5 == 0 then 1 else 0) + (if u % 7 == 0 then 1 else 0))

def w5 (u : Nat) : Nat :=
  Nat.min 2 ((if u % 2 == 0 then 1 else 0) + (if u % 3 == 0 then 1 else 0) +
             (if u % 5 == 0 then 1 else 0) + (if u % 7 == 0 then 1 else 0) +
             (if u % 11 == 0 then 1 else 0))

theorem w3_periodic (u : Nat) : w3 (u + 30) = w3 u := by
  unfold w3
  have h2 : (u + 30) % 2 = u % 2 := by omega
  have h3 : (u + 30) % 3 = u % 3 := by omega
  have h5 : (u + 30) % 5 = u % 5 := by omega
  simp only [h2, h3, h5]

theorem w4_periodic (u : Nat) : w4 (u + 210) = w4 u := by
  unfold w4
  have h2 : (u + 210) % 2 = u % 2 := by omega
  have h3 : (u + 210) % 3 = u % 3 := by omega
  have h5 : (u + 210) % 5 = u % 5 := by omega
  have h7 : (u + 210) % 7 = u % 7 := by omega
  simp only [h2, h3, h5, h7]

theorem w5_periodic (u : Nat) : w5 (u + 2310) = w5 u := by
  unfold w5
  have h2 : (u + 2310) % 2 = u % 2 := by omega
  have h3 : (u + 2310) % 3 = u % 3 := by omega
  have h5 : (u + 2310) % 5 = u % 5 := by omega
  have h7 : (u + 2310) % 7 = u % 7 := by omega
  have h11 : (u + 2310) % 11 = u % 11 := by omega
  simp only [h2, h3, h5, h7, h11]

/-- Exact Garner CRT shifts mapping any `(a p mod p)_{p ∈ P_k}` to zero residue mod `M_k`. -/
def crtShift3 (a : Nat → Nat) : Nat :=
  (30 - (15 * (a 2 % 2) + 10 * (a 3 % 3) + 6 * (a 5 % 5)) % 30) % 30

def crtShift4 (a : Nat → Nat) : Nat :=
  (210 - (105 * (a 2 % 2) + 70 * (a 3 % 3) + 126 * (a 5 % 5) + 120 * (a 7 % 7)) % 210) % 210

def crtShift5 (a : Nat → Nat) : Nat :=
  (2310 - (1155 * (a 2 % 2) + 1540 * (a 3 % 3) + 1386 * (a 5 % 5) +
           330 * (a 7 % 7) + 210 * (a 11 % 11)) % 2310) % 2310

theorem effSum_P3_eq_winSum (a : Nat → Nat) (n : Nat) :
    effSum P3 a n = winSum w3 (crtShift3 a + 1) n := by
  unfold effSum winSum
  apply sumList_map_eq
  intro i _
  have h2 : ((i + 1) % 2 == a 2 % 2) = ((crtShift3 a + 1 + i) % 2 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift3]; constructor <;> intro h <;> omega
  have h3 : ((i + 1) % 3 == a 3 % 3) = ((crtShift3 a + 1 + i) % 3 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift3]; constructor <;> intro h <;> omega
  have h5 : ((i + 1) % 5 == a 5 % 5) = ((crtShift3 a + 1 + i) % 5 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift3]; constructor <;> intro h <;> omega
  simp only [hitCount, hitB, w3, P3, List.map_cons, List.map_nil, sumList, h2, h3, h5, Nat.add_zero, Nat.add_assoc]

theorem effSum_P4_eq_winSum (a : Nat → Nat) (n : Nat) :
    effSum P4 a n = winSum w4 (crtShift4 a + 1) n := by
  unfold effSum winSum
  apply sumList_map_eq
  intro i _
  have h2 : ((i + 1) % 2 == a 2 % 2) = ((crtShift4 a + 1 + i) % 2 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift4]; constructor <;> intro h <;> omega
  have h3 : ((i + 1) % 3 == a 3 % 3) = ((crtShift4 a + 1 + i) % 3 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift4]; constructor <;> intro h <;> omega
  have h5 : ((i + 1) % 5 == a 5 % 5) = ((crtShift4 a + 1 + i) % 5 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift4]; constructor <;> intro h <;> omega
  have h7 : ((i + 1) % 7 == a 7 % 7) = ((crtShift4 a + 1 + i) % 7 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift4]; constructor <;> intro h <;> omega
  simp only [hitCount, hitB, w4, P4, List.map_cons, List.map_nil, sumList, h2, h3, h5, h7, Nat.add_zero, Nat.add_assoc]

theorem effSum_P5_eq_winSum (a : Nat → Nat) (n : Nat) :
    effSum P5 a n = winSum w5 (crtShift5 a + 1) n := by
  unfold effSum winSum
  apply sumList_map_eq
  intro i _
  have h2 : ((i + 1) % 2 == a 2 % 2) = ((crtShift5 a + 1 + i) % 2 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift5]; constructor <;> intro h <;> omega
  have h3 : ((i + 1) % 3 == a 3 % 3) = ((crtShift5 a + 1 + i) % 3 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift5]; constructor <;> intro h <;> omega
  have h5 : ((i + 1) % 5 == a 5 % 5) = ((crtShift5 a + 1 + i) % 5 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift5]; constructor <;> intro h <;> omega
  have h7 : ((i + 1) % 7 == a 7 % 7) = ((crtShift5 a + 1 + i) % 7 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift5]; constructor <;> intro h <;> omega
  have h11 : ((i + 1) % 11 == a 11 % 11) = ((crtShift5 a + 1 + i) % 11 == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, crtShift5]; constructor <;> intro h <;> omega
  simp only [hitCount, hitB, w5, P5, List.map_cons, List.map_nil, sumList, h2, h3, h5, h7, h11, Nat.add_zero, Nat.add_assoc]

/-- Theorem 2.6 (Exact Primorial-Waste Period Constants):
    `E_3 = 30` (`W_3 = 1`), `E_4 = 232` (`W_4 = 15`), `E_5 = 2692` (`W_5 = 235`),
    verified with bounded 2D recursion depth `≤ 55`. -/
theorem primorial_waste_exact_constants :
    winSum w3 0 30 = 30 ∧
    (15 + 10 + 6 - winSum w3 0 30 = 1) ∧
    winSum w4 0 210 = 232 ∧
    (105 + 70 + 42 + 30 - winSum w4 0 210 = 15) ∧
    winSum w5 0 2310 = 2692 ∧
    (1155 + 770 + 462 + 330 + 210 - winSum w5 0 2310 = 235) := by
  have h3 : winSum w3 0 30 = 30 := by
    have hEq : winSum2D w3 0 5 6 = winSum w3 0 30 := winSum2D_eq w3 5 6 0
    have hcomp : winSum2D w3 0 5 6 = 30 := by decide
    exact hEq.symm.trans hcomp
  have h4 : winSum w4 0 210 = 232 := by
    have hEq : winSum2D w4 0 14 15 = winSum w4 0 210 := winSum2D_eq w4 14 15 0
    have hcomp : winSum2D w4 0 14 15 = 232 := by decide
    exact hEq.symm.trans hcomp
  have h5 : winSum w5 0 2310 = 2692 := by
    have hEq : winSum2D w5 0 42 55 = winSum w5 0 2310 := winSum2D_eq w5 42 55 0
    have hcomp : winSum2D w5 0 42 55 = 2692 := by decide
    exact hEq.symm.trans hcomp
  exact ⟨h3, by omega, h4, by omega, h5, by omega⟩

/-! ### Certified Decision Bridges for Bare, `P_3`, `P_4`, and `P_5` Obstructions -/

def checkBare (n : Nat) : Bool :=
  decide (bareCapacity n < 2 * n)

def checkP3 (n : Nat) : Bool :=
  let P := (primesUpTo n).filter (fun p => decide (p ≤ 5))
  let Q := (primesUpTo n).filter (fun p => !(decide (p ≤ 5)))
  let remCap := sumCap Q n
  let q := n / 30
  let r := n % 30
  (P == P3) &&
  decide (q * 30 + remCap < 2 * n) &&
  checkSlide2D w3 5 6 r (2 * n - 1 - q * 30 - remCap)

def checkP4 (n : Nat) : Bool :=
  let P := (primesUpTo n).filter (fun p => decide (p ≤ 7))
  let Q := (primesUpTo n).filter (fun p => !(decide (p ≤ 7)))
  let remCap := sumCap Q n
  let q := n / 210
  let r := n % 210
  (P == P4) &&
  decide (q * 232 + remCap < 2 * n) &&
  checkSlide2D w4 14 15 r (2 * n - 1 - q * 232 - remCap)

def checkP5 (n : Nat) : Bool :=
  let P := (primesUpTo n).filter (fun p => decide (p ≤ 11))
  let Q := (primesUpTo n).filter (fun p => !(decide (p ≤ 11)))
  let remCap := sumCap Q n
  let q := n / 2310
  let r := n % 2310
  (P == P5) &&
  decide (q * 2692 + remCap < 2 * n) &&
  checkSlide2D w5 42 55 r (2 * n - 1 - q * 2692 - remCap)

theorem not_twoCoverable_of_checkBare (n : Nat) (h : checkBare n = true) : ¬ TwoCoverable n := by
  intro hcov
  have hge := twoCoverable_implies_bareCapacity_ge n hcov
  unfold checkBare at h
  simp at h
  omega

theorem not_twoCoverable_of_checkP3 (n : Nat) (h : checkP3 n = true) : ¬ TwoCoverable n := by
  intro hcov
  obtain ⟨a, ha⟩ := twoCoverable_implies_split_bound n (fun p => decide (p ≤ 5)) hcov
  unfold checkP3 at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hP, hlt⟩, hslide⟩
  rw [hP, effSum_P3_eq_winSum, winSum_div_mod w3 30 (by decide) w3_periodic] at ha
  have hE : winSum w3 0 30 = 30 := primorial_waste_exact_constants.1
  rw [hE] at ha
  have hwin := checkSlide2D_sound w3 5 6 (n % 30) _ hslide ((crtShift3 a + 1) % 30) (Nat.mod_lt _ (by decide))
  omega

theorem not_twoCoverable_of_checkP4 (n : Nat) (h : checkP4 n = true) : ¬ TwoCoverable n := by
  intro hcov
  obtain ⟨a, ha⟩ := twoCoverable_implies_split_bound n (fun p => decide (p ≤ 7)) hcov
  unfold checkP4 at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hP, hlt⟩, hslide⟩
  rw [hP, effSum_P4_eq_winSum, winSum_div_mod w4 210 (by decide) w4_periodic] at ha
  have hE : winSum w4 0 210 = 232 := primorial_waste_exact_constants.2.2.1
  rw [hE] at ha
  have hwin := checkSlide2D_sound w4 14 15 (n % 210) _ hslide ((crtShift4 a + 1) % 210) (Nat.mod_lt _ (by decide))
  omega

theorem not_twoCoverable_of_checkP5 (n : Nat) (h : checkP5 n = true) : ¬ TwoCoverable n := by
  intro hcov
  obtain ⟨a, ha⟩ := twoCoverable_implies_split_bound n (fun p => decide (p ≤ 11)) hcov
  unfold checkP5 at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hP, hlt⟩, hslide⟩
  rw [hP, effSum_P5_eq_winSum, winSum_div_mod w5 2310 (by decide) w5_periodic] at ha
  have hE : winSum w5 0 2310 = 2692 := primorial_waste_exact_constants.2.2.2.2.1
  rw [hE] at ha
  have hwin := checkSlide2D_sound w5 42 55 (n % 2310) _ hslide ((crtShift5 a + 1) % 2310) (Nat.mod_lt _ (by decide))
  omega

private theorem check_all_range (lo len : Nat) (f : Nat → Bool)
    (h : (List.range len).all (fun i => f (lo + i)) = true) :
    ∀ n, lo ≤ n → n < lo + len → f n = true := by
  intro n h1 h2
  have hmem : n - lo ∈ List.range len := by rw [List.mem_range]; omega
  have := List.all_eq_true.mp h (n - lo) hmem
  have hEq : lo + (n - lo) = n := by omega
  rw [hEq] at this
  exact this

/-- Theorem 2.7 (Exact Bare Barrier at `n = 137` Shattered by `P_3`):
    Bare double-counting hits exact equality `S(137) = 274 = 2 * 137` (failing to rule out
    `n = 137`), while `P_3 = {2, 3, 5}` primorial waste unconditionally proves `¬ TwoCoverable 137`. -/
theorem erdos689_bare_tight_137_killed_by_P3 :
    bareCapacity 137 = 274 ∧ ¬ TwoCoverable 137 := by
  refine ⟨by decide, not_twoCoverable_of_checkP3 137 (by decide)⟩

/-- Theorem 2.8 (Exact Full-Period Zero-Remainder Proof at `n = 210` via `P_4`):
    Despite a bare capacity surplus `S(210) = 434 = 420 + 14`, the exact `P_4` period constant
    `E_4 = 232` plus tail capacity `187` gives `419 < 420`, proving `¬ TwoCoverable 210`. -/
theorem erdos689_full_period_210_via_P4 :
    bareCapacity 210 = 434 ∧
    sumCap ((primesUpTo 210).filter (fun p => !(decide (p ≤ 7)))) 210 = 187 ∧
    ¬ TwoCoverable 210 := by
  refine ⟨by decide, by decide, not_twoCoverable_of_checkP4 210 (by decide)⟩

private theorem erdos689_block_1_136 :
    ∀ n, 1 ≤ n → n ≤ 136 → ¬ TwoCoverable n := by
  have hall : (List.range 136).all (fun i => checkBare (1 + i)) = true := by decide
  intro n h1 h2
  exact not_twoCoverable_of_checkBare n (check_all_range 1 136 checkBare hall n h1 (by omega))

private theorem erdos689_block_137_166 :
    ∀ n, 137 ≤ n → n ≤ 166 → ¬ TwoCoverable n := by
  have hall : (List.range 30).all (fun i => checkP3 (137 + i)) = true := by decide
  intro n h1 h2
  exact not_twoCoverable_of_checkP3 n (check_all_range 137 30 checkP3 hall n h1 (by omega))

private theorem erdos689_block_167_198 :
    ∀ n, 167 ≤ n → n ≤ 198 → ¬ TwoCoverable n := by
  have hall : (List.range 32).all (fun i => checkP4 (167 + i)) = true := by decide
  intro n h1 h2
  exact not_twoCoverable_of_checkP4 n (check_all_range 167 32 checkP4 hall n h1 (by omega))

private theorem erdos689_block_201_210 :
    ∀ n, 201 ≤ n → n ≤ 210 → ¬ TwoCoverable n := by
  have hall : (List.range 10).all (fun i => checkP4 (201 + i)) = true := by decide
  intro n h1 h2
  exact not_twoCoverable_of_checkP4 n (check_all_range 201 10 checkP4 hall n h1 (by omega))

/-- Monotonicity-batched `P_5` elimination: a SINGLE `checkSlide2D w5 42 55 R B` certificate
    simultaneously rules out every `n ≤ R` (`n < 2310`) with `P = P5` and `B + remCap(n) < 2n`! -/
theorem not_twoCoverable_of_P5_bound (n R B : Nat) (hnR : n ≤ R) (hR : R < 2310)
    (hP : (primesUpTo n).filter (fun p => decide (p ≤ 11)) = P5)
    (hRem : B + sumCap ((primesUpTo n).filter (fun p => !(decide (p ≤ 11)))) n < 2 * n)
    (hSlide : checkSlide2D w5 42 55 R B = true) : ¬ TwoCoverable n := by
  intro hcov
  obtain ⟨a, ha⟩ := twoCoverable_implies_split_bound n (fun p => decide (p ≤ 11)) hcov
  rw [hP, effSum_P5_eq_winSum, winSum_eq_of_periodic w5 2310 (by decide) w5_periodic] at ha
  have hmono : winSum w5 ((crtShift5 a + 1) % 2310) n ≤ winSum w5 ((crtShift5 a + 1) % 2310) R :=
    winSum_le_of_le w5 _ n R hnR
  have hwin := checkSlide2D_sound w5 42 55 R B hSlide ((crtShift5 a + 1) % 2310) (Nat.mod_lt _ (by decide))
  have _ := hR
  omega

private theorem checkP5Range (lo len B : Nat)
    (h : (List.range len).all (fun i =>
      let n := lo + i
      ((primesUpTo n).filter (fun p => decide (p ≤ 11)) == P5) &&
      decide (B + sumCap ((primesUpTo n).filter (fun p => !(decide (p ≤ 11)))) n < 2 * n)) = true)
    (R : Nat) (hR : R < 2310) (hTop : lo + len ≤ R + 1)
    (hSlide : checkSlide2D w5 42 55 R B = true) :
    ∀ n, lo ≤ n → n < lo + len → ¬ TwoCoverable n := by
  intro n h1 h2
  have hmem : n - lo ∈ List.range len := by rw [List.mem_range]; omega
  have hall := List.all_eq_true.mp h (n - lo) hmem
  have hEq : lo + (n - lo) = n := by omega
  simp only [hEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact not_twoCoverable_of_P5_bound n R B (by omega) hR hall.1 hall.2 hSlide

private theorem erdos689_p5_199_200 :
    ∀ n, 199 ≤ n → n ≤ 200 → ¬ TwoCoverable n := by
  have h := checkP5Range 199 2 238 (by decide) 200 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_211_214 :
    ∀ n, 211 ≤ n → n ≤ 214 → ¬ TwoCoverable n := by
  have h := checkP5Range 211 4 253 (by decide) 214 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_215_217 :
    ∀ n, 215 ≤ n → n ≤ 217 → ¬ TwoCoverable n := by
  have h := checkP5Range 215 3 257 (by decide) 217 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_218_220 :
    ∀ n, 218 ≤ n → n ≤ 220 → ¬ TwoCoverable n := by
  have h := checkP5Range 218 3 260 (by decide) 220 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_221_223 :
    ∀ n, 221 ≤ n → n ≤ 223 → ¬ TwoCoverable n := by
  have h := checkP5Range 221 3 264 (by decide) 223 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_224_225 :
    ¬ TwoCoverable 224 ∧ ¬ TwoCoverable 225 :=
  ⟨not_twoCoverable_of_P5_bound 224 224 265 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide),
   not_twoCoverable_of_P5_bound 225 225 267 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)⟩

private theorem erdos689_p5_226_228 :
    ∀ n, 226 ≤ n → n ≤ 228 → ¬ TwoCoverable n := by
  have h := checkP5Range 226 3 270 (by decide) 228 (by decide) (by decide) (by decide)
  intro n h1 h2; exact h n h1 (by omega)

private theorem erdos689_p5_229_232 :
    ¬ TwoCoverable 229 ∧ ¬ TwoCoverable 230 ∧ ¬ TwoCoverable 231 ∧ ¬ TwoCoverable 232 :=
  ⟨not_twoCoverable_of_P5_bound 229 229 271 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide),
   not_twoCoverable_of_P5_bound 230 230 272 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide),
   not_twoCoverable_of_P5_bound 231 231 273 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide),
   not_twoCoverable_of_P5_bound 232 232 275 (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)⟩

/-- Theorem 2.9 (Master Unconditional Erdős #689 Impossibility through `n = 232`):
    For EVERY integer `1 ≤ n ≤ 232` without exception, no choice of residue classes
    `(a_p)_{p ≤ n}` covers `[1, n]` at least twice. -/
theorem erdos689_unconditional_impossibility_1_to_232 :
    ∀ n : Nat, 1 ≤ n → n ≤ 232 → ¬ TwoCoverable n := by
  intro n h1 h2
  by_cases c1 : n ≤ 136
  · exact erdos689_block_1_136 n h1 c1
  · by_cases c2 : n ≤ 166
    · exact erdos689_block_137_166 n (by omega) c2
    · by_cases c3 : n ≤ 198
      · exact erdos689_block_167_198 n (by omega) c3
      · by_cases c4 : n ≤ 200
        · exact erdos689_p5_199_200 n (by omega) c4
        · by_cases c5 : n ≤ 210
          · exact erdos689_block_201_210 n (by omega) c5
          · by_cases c6 : n ≤ 214
            · exact erdos689_p5_211_214 n (by omega) c6
            · by_cases c7 : n ≤ 217
              · exact erdos689_p5_215_217 n (by omega) c7
              · by_cases c8 : n ≤ 220
                · exact erdos689_p5_218_220 n (by omega) c8
                · by_cases c9 : n ≤ 223
                  · exact erdos689_p5_221_223 n (by omega) c9
                  · by_cases c10 : n = 224
                    · subst c10; exact erdos689_p5_224_225.1
                    · by_cases c11 : n = 225
                      · subst c11; exact erdos689_p5_224_225.2
                      · by_cases c12 : n ≤ 228
                        · exact erdos689_p5_226_228 n (by omega) c12
                        · by_cases c13 : n = 229
                          · subst c13; exact erdos689_p5_229_232.1
                          · by_cases c14 : n = 230
                            · subst c14; exact erdos689_p5_229_232.2.1
                            · by_cases c15 : n = 231
                              · subst c15; exact erdos689_p5_229_232.2.2.1
                              · have h232 : n = 232 := by omega
                                subst h232; exact erdos689_p5_229_232.2.2.2

end AutoImplicitCovering.Erdos689PrimeCovering
