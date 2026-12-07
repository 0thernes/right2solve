module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum 2 (`mo-298064`): Non-Degenerate Symmetric Matrix Trace-Rank Counterexamples & Infinite Prime Family

Addresses Left to Solve `proofs/mo-298064.lean`, which refuted Singh's MathOverflow 298064
conjecture (`|S_a(t, m)| ≤ |S_0(t, m)|` over a finite field `𝔽_q`) using only the degenerate
`1 × 1` case (`m = t = 1` over `𝔽_2`).

Here we establish, completely constructively (zero Mathlib, zero `Classical.choice`):
1. **Exact Non-Degenerate Finite Enumerations (`m ≥ 2`):**
   - `(𝔽_2, m=2, t=1)`: `|S_0| = 1 < 2 = |S_1|`
   - `(𝔽_2, m=3, t=3)`: `|S_0| = 12 < 16 = |S_1|`
   - `(𝔽_3, m=3, t=1)`: `|S_0| = 8 < 9 = |S_1| = |S_2|`
   - `(𝔽_5, m=2, t=2)`: `|S_0| = 16 < 21 = |S_1|`
2. **Infinite Non-Degenerate Prime Family Theorem (`m = 2, t = 1`, ALL primes `p ≡ 3 (mod 4)`):**
   - Constructive orbit-of-4 proof that `-1` is a quadratic non-residue modulo every prime
     `p ≡ 3 (mod 4)`.
   - Consequently, `S_0(1, 2; 𝔽_p) = ∅` (`|S_0| = 0`), whereas for EVERY nonzero `a ∈ 𝔽_p×`,
     `diag(a, 0) ∈ S_a(1, 2; 𝔽_p)` (`|S_a| ≥ 1 > 0`).
-/

@[expose] public section

namespace LTSAudit.SymMatrixTraceRank

/-- Elementary constructive primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Prime divisor property: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      cases hp.2 _ hdvd with
      | inl h1 => exact h1
      | inr hp_eq =>
        have : p ∣ a := hp_eq ▸ Nat.gcd_dvd_right p a
        exact False.elim (hpa this)
    exact hcop.dvd_of_dvd_mul_left h

/-! ## Constructive Extended Euclidean Algorithm (Bézout Identity) -/

/-- Extended Euclidean algorithm returning `(s, t) : Int × Int` with `gcd a b = a * s + b * t`. -/
def extGcd : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let r := a % (b + 1)
    let q := a / (b + 1)
    let st := extGcd (b + 1) r
    (st.2, st.1 - Int.ofNat q * st.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem extGcd_spec (a : Nat) : ∀ b : Nat,
    Int.ofNat (Nat.gcd a b) = Int.ofNat a * (extGcd a b).1 + Int.ofNat b * (extGcd a b).2
  | 0 => by simp [extGcd]
  | b' + 1 => by
    have ih := extGcd_spec (b' + 1) (a % (b' + 1))
    have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
      have h1 : Nat.gcd (b' + 1) a = Nat.gcd (a % (b' + 1)) (b' + 1) := Nat.gcd_rec (b' + 1) a
      rw [Nat.gcd_comm a (b' + 1), h1, Nat.gcd_comm]
    have hdiv : a = (b' + 1) * (a / (b' + 1)) + a % (b' + 1) := (Nat.div_add_mod a (b' + 1)).symm
    have hdiv_i : (a : Int) = ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) +
        ((a % (b' + 1) : Nat) : Int) := by
      have hcast : ((a : Nat) : Int) = (((b' + 1) * (a / (b' + 1)) + a % (b' + 1) : Nat) : Int) :=
        congrArg Int.ofNat hdiv
      simpa using hcast
    have hext : extGcd a (b' + 1) =
        ((extGcd (b' + 1) (a % (b' + 1))).2,
         (extGcd (b' + 1) (a % (b' + 1))).1 - Int.ofNat (a / (b' + 1)) * (extGcd (b' + 1) (a % (b' + 1))).2) := by
      rw [extGcd]
    rw [hgcd, hext]
    simp only [Int.ofNat_eq_natCast] at ih ⊢
    rw [ih, hdiv_i]
    let s1 := (extGcd (b' + 1) (a % (b' + 1))).1
    let t1 := (extGcd (b' + 1) (a % (b' + 1))).2
    let B : Int := ((b' + 1 : Nat) : Int)
    let Q : Int := ((a / (b' + 1) : Nat) : Int)
    let R : Int := ((a % (b' + 1) : Nat) : Int)
    change B * s1 + R * t1 = (B * Q + R) * t1 + B * (s1 - Q * t1)
    simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
termination_by b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b')

/-! ## Constructive Orbit-of-4 Lemma on `List Nat` -/

private theorem mem_erase_of_ne {x y : Nat} {l : List Nat}
    (hne : x ≠ y) (hx : x ∈ l) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ ht => exact ht
    · have hbeq : (a == y) = false := beq_false_of_ne hay
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

private theorem nodup_erase {l : List Nat} {y : Nat} (h : l.Nodup) : (l.erase y).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay; simp only [beq_self_eq_true, ↓reduceIte]; exact h.2
    · have hbeq : (a == y) = false := beq_false_of_ne hay
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun ha => h.1 (List.mem_of_mem_erase ha), ih h.2⟩

private theorem length_erase_of_mem {l : List Nat} {y : Nat} (hy : y ∈ l) :
    (l.erase y).length + 1 = l.length := by
  induction l with
  | nil => cases hy
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
    · have hbeq : (a == y) = false := beq_false_of_ne hay
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases hy with
      | head => exact False.elim (hay rfl)
      | tail _ ht =>
        have h := ih ht
        omega

private theorem not_mem_erase_of_nodup {l : List Nat} {y : Nat} (h : l.Nodup) :
    y ∉ l.erase y := by
  induction l with
  | nil => intro hm; cases hm
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay; simp only [beq_self_eq_true, ↓reduceIte]; exact h.1
    · have hbeq : (a == y) = false := beq_false_of_ne hay
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      intro hm
      cases hm with
      | head => exact hay rfl
      | tail _ htail => exact ih h.2 htail

/-- If a duplicate-free list `l` of elements satisfying `P` is closed under a map `f`
whose restriction to `P` has exact order 4 and no fixed points of `f, f^2, f^3`, then `4 ∣ l.length`. -/
theorem four_dvd_length_of_order4 (P : Nat → Prop) (f : Nat → Nat)
    (hP_closed : ∀ x, P x → P (f x))
    (hord4 : ∀ x, P x → f (f (f (f x))) = x)
    (hfree : ∀ x, P x → x ≠ f x ∧ x ≠ f (f x) ∧ x ≠ f (f (f x))) :
    ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.Nodup →
      (∀ x, x ∈ l → P x) → (∀ x, x ∈ l → f x ∈ l) → 4 ∣ l.length := by
  intro n
  induction n with
  | zero =>
    intro l hlen _ _ _
    have h0 : l.length = 0 := by omega
    rw [h0]; exact Nat.dvd_zero 4
  | succ n ih =>
    intro l hlen hnd hPl hclosed
    match l with
    | [] => exact Nat.dvd_zero 4
    | a :: rest =>
      let l0 := a :: rest
      let a1 := f a
      let a2 := f a1
      let a3 := f a2
      have ha0 : a ∈ l0 := List.Mem.head _
      have hPa : P a := hPl a ha0
      have hPa1 : P a1 := hP_closed a hPa
      have hPa2 : P a2 := hP_closed a1 hPa1
      have ha1 : a1 ∈ l0 := hclosed a ha0
      have ha2 : a2 ∈ l0 := hclosed a1 ha1
      have ha3 : a3 ∈ l0 := hclosed a2 ha2
      have hne01 : a ≠ a1 := (hfree a hPa).1
      have hne02 : a ≠ a2 := (hfree a hPa).2.1
      have hne03 : a ≠ a3 := (hfree a hPa).2.2
      have hne12 : a1 ≠ a2 := (hfree a1 hPa1).1
      have hne13 : a1 ≠ a3 := (hfree a1 hPa1).2.1
      have hne23 : a2 ≠ a3 := (hfree a2 hPa2).1
      let l1 := l0.erase a
      let l2 := l1.erase a1
      let l3 := l2.erase a2
      let l4 := l3.erase a3
      have ha1_l1 : a1 ∈ l1 := mem_erase_of_ne hne01.symm ha1
      have ha2_l1 : a2 ∈ l1 := mem_erase_of_ne hne02.symm ha2
      have ha3_l1 : a3 ∈ l1 := mem_erase_of_ne hne03.symm ha3
      have ha2_l2 : a2 ∈ l2 := mem_erase_of_ne hne12.symm ha2_l1
      have ha3_l2 : a3 ∈ l2 := mem_erase_of_ne hne13.symm ha3_l1
      have ha3_l3 : a3 ∈ l3 := mem_erase_of_ne hne23.symm ha3_l2
      have hlen1 : l1.length + 1 = l0.length := length_erase_of_mem ha0
      have hlen2 : l2.length + 1 = l1.length := length_erase_of_mem ha1_l1
      have hlen3 : l3.length + 1 = l2.length := length_erase_of_mem ha2_l2
      have hlen4 : l4.length + 1 = l3.length := length_erase_of_mem ha3_l3
      have hnd1 : l1.Nodup := nodup_erase hnd
      have hnd2 : l2.Nodup := nodup_erase hnd1
      have hnd3 : l3.Nodup := nodup_erase hnd2
      have hnd4 : l4.Nodup := nodup_erase hnd3
      have hPl4 : ∀ x, x ∈ l4 → P x := fun x hx =>
        hPl x (List.mem_of_mem_erase (List.mem_of_mem_erase
          (List.mem_of_mem_erase (List.mem_of_mem_erase hx))))
      have hclosed4 : ∀ x, x ∈ l4 → f x ∈ l4 := by
        intro x hx4
        have hx3 : x ∈ l3 := List.mem_of_mem_erase hx4
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx3
        have hx1 : x ∈ l1 := List.mem_of_mem_erase hx2
        have hx0 : x ∈ l0 := List.mem_of_mem_erase hx1
        have hPx : P x := hPl x hx0
        have hfx0 : f x ∈ l0 := hclosed x hx0
        have hne_x_a : x ≠ a := fun h => not_mem_erase_of_nodup hnd (h ▸ hx1)
        have hne_x_a1 : x ≠ a1 := fun h => not_mem_erase_of_nodup hnd1 (h ▸ hx2)
        have hne_x_a2 : x ≠ a2 := fun h => not_mem_erase_of_nodup hnd2 (h ▸ hx3)
        have hne_x_a3 : x ≠ a3 := fun h => not_mem_erase_of_nodup hnd3 (h ▸ hx4)
        have hfinj : ∀ u v, P u → P v → f u = f v → u = v := by
          intro u v hPu hPv huv
          have h3 := congrArg (fun t => f (f (f t))) huv
          rw [hord4 u hPu, hord4 v hPv] at h3
          exact h3
        have hPa3 : P a3 := hP_closed a2 hPa2
        have hfx_ne_a : f x ≠ a := fun h => hne_x_a3 (hfinj x a3 hPx hPa3 (by rw [h]; exact (hord4 a hPa).symm))
        have hfx_ne_a1 : f x ≠ a1 := fun h => hne_x_a (hfinj x a hPx hPa h)
        have hfx_ne_a2 : f x ≠ a2 := fun h => hne_x_a1 (hfinj x a1 hPx hPa1 h)
        have hfx_ne_a3 : f x ≠ a3 := fun h => hne_x_a2 (hfinj x a2 hPx hPa2 h)
        exact mem_erase_of_ne hfx_ne_a3
          (mem_erase_of_ne hfx_ne_a2
            (mem_erase_of_ne hfx_ne_a1
              (mem_erase_of_ne hfx_ne_a hfx0)))
      have hlen1' : l1.length + 1 = (a :: rest).length := hlen1
      have hlen_l4_le : l4.length ≤ n := by omega
      have hdvd4 : 4 ∣ l4.length := ih l4 hlen_l4_le hnd4 hPl4 hclosed4
      rcases hdvd4 with ⟨q, hq⟩
      refine ⟨q + 1, ?_⟩
      omega

private theorem range'_nodup (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih (s + 1)⟩
    intro hmem
    rw [List.mem_range'] at hmem
    omega

/-- Constructive quadratic non-residuacity of `-1` modulo every prime `p ≡ 3 (mod 4)`:
no integer `u` satisfies `p ∣ (u * u + 1)`. -/
theorem not_sq_neg_one_mod_prime_3mod4 (p : Nat) (hp : IsPrime p) (hp3 : p % 4 = 3) :
    ∀ u : Nat, ¬ (p ∣ u * u + 1) := by
  intro u hu
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  have hmod_uu : (u * u) % p = p - 1 := by
    rcases hu with ⟨k, hk⟩
    have h2 : u * u = p * (k - 1) + (p - 1) := by
      have : p * k = p * (k - 1) + p := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ]
      omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  let P : Nat → Prop := fun x => 1 ≤ x ∧ x < p
  let f : Nat → Nat := fun x => (u * x) % p
  have hu_ndvd : ¬ (p ∣ u) := by
    intro hpu
    have : p ∣ 1 := by
      have h1 : p ∣ u * u := Nat.dvd_trans hpu (Nat.dvd_mul_right u u)
      exact (Nat.dvd_add_right h1).mp hu
    have := Nat.le_of_dvd (by omega) this
    omega
  have hf_closed : ∀ x, P x → P (f x) := by
    intro x hx
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_cases hz : (u * x) % p = 0
    · have hdvd : p ∣ u * x := Nat.dvd_of_mod_eq_zero hz
      cases prime_dvd_mul hp hdvd with
      | inl h1 => exact False.elim (hu_ndvd h1)
      | inr h2 =>
        have := Nat.le_of_dvd (by omega) h2
        omega
    · dsimp only [f]; omega
  have hf2 : ∀ x, P x → f (f x) = p - x := by
    intro x hx
    change (u * ((u * x) % p)) % p = p - x
    have h1 : (u * ((u * x) % p)) % p = (u * u * x) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    rw [h1]
    have h2 : (u * u * x) % p = ((p - 1) * x) % p := by
      rw [Nat.mul_mod (u * u) x p, hmod_uu, Nat.mul_mod (p - 1) x p,
        Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    rw [h2]
    have h3 : (p - 1) * x + x = p * x := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * x + x = (p - 1) * x + 1 * x := by omega
        _ = ((p - 1) + 1) * x := by rw [Nat.add_mul]
        _ = p * x := by rw [← hp1]
    have h4 : (p - 1) * x = p * (x - 1) + (p - x) := by
      have hx1 : 1 ≤ x := hx.1
      have hxp : x < p := hx.2
      have hpx : p * x = p * (x - 1) + p := by
        cases hxv : x with
        | zero => omega
        | succ _ => simp [Nat.mul_succ]
      rw [hpx] at h3
      omega
    have hlt_px : p - x < p := by have := hx.1; omega
    rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_px]
  have hf4 : ∀ x, P x → f (f (f (f x))) = x := by
    intro x hx
    have hfx := hf_closed x hx
    have hffx := hf_closed (f x) hfx
    rw [hf2 (f (f x)) hffx, hf2 x hx]
    have := hx.1; have := hx.2; omega
  have hf_free : ∀ x, P x → x ≠ f x ∧ x ≠ f (f x) ∧ x ≠ f (f (f x)) := by
    intro x hx
    have hne2 : x ≠ f (f x) := by
      intro h
      rw [hf2 x hx] at h
      omega
    have hne1 : x ≠ f x := by
      intro h
      have h2 := congrArg f h
      exact hne2 (h.trans h2)
    have hne3 : x ≠ f (f (f x)) := by
      intro h
      have h2 := congrArg f h
      rw [hf4 x hx] at h2
      exact hne1 h2.symm
    exact ⟨hne1, hne2, hne3⟩
  let ulist := List.range' 1 (p - 1)
  have hlen : ulist.length = p - 1 := by simp [ulist]
  have hnd : ulist.Nodup := range'_nodup 1 (p - 1)
  have hPl : ∀ x, x ∈ ulist → P x := by
    intro x hx
    rw [List.mem_range'] at hx
    rcases hx with ⟨i, hi, rfl⟩
    change 1 ≤ 1 + 1 * i ∧ 1 + 1 * i < p
    omega
  have hmem_f : ∀ x, x ∈ ulist → f x ∈ ulist := by
    intro x hx
    have hfx := hf_closed x (hPl x hx)
    rw [List.mem_range']
    refine ⟨f x - 1, by have := hfx.1; have := hfx.2; omega, ?_⟩
    have := hfx.1
    omega
  have hdvd : 4 ∣ ulist.length :=
    four_dvd_length_of_order4 P f hf_closed hf4 hf_free ulist.length ulist
      (Nat.le_refl _) hnd hPl hmem_f
  rw [hlen] at hdvd
  omega

/-- Over `𝔽_p` for ANY prime `p ≡ 3 (mod 4)`, if `x^2 + y^2 ≡ 0 (mod p)` with `x, y < p`,
then `x = 0 ∧ y = 0`. -/
theorem sum_two_squares_mod_prime_3mod4_zero (p : Nat) (hp : IsPrime p) (hp3 : p % 4 = 3)
    (x y : Nat) (hx : x < p) (hy : y < p) (hsum : p ∣ x * x + y * y) :
    x = 0 ∧ y = 0 := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [Nat.mul_zero, Nat.add_zero] at hsum
    cases prime_dvd_mul hp hsum with
    | inl h =>
      have : x = 0 := by
        cases x with
        | zero => rfl
        | succ _ => have := Nat.le_of_dvd (by omega) h; omega
      exact ⟨this, rfl⟩
    | inr h =>
      have : x = 0 := by
        cases x with
        | zero => rfl
        | succ _ => have := Nat.le_of_dvd (by omega) h; omega
      exact ⟨this, rfl⟩
  · exfalso
    have hy_cop : Nat.gcd y p = 1 := by
      have hdvd := Nat.gcd_dvd_right y p
      cases hp.2 _ hdvd with
      | inl h1 => exact h1
      | inr hp_eq =>
        have hpy : p ∣ y := hp_eq ▸ Nat.gcd_dvd_left y p
        have := Nat.le_of_dvd (by omega) hpy
        omega
    have hbez := extGcd_spec y p
    rw [hy_cop] at hbez
    let s : Int := (extGcd y p).1
    let t : Int := (extGcd y p).2
    let inv : Nat := (s % (p : Int)).toNat
    have hp_ne0 : (p : Int) ≠ 0 := by
      intro h0
      have hpz : p = 0 := Int.ofNat.inj h0
      have := hp.1
      omega
    have hinv_mod : (inv : Int) = s % (p : Int) := by
      dsimp only [inv]
      have hnn : 0 ≤ s % (p : Int) := Int.emod_nonneg s hp_ne0
      exact Int.toNat_of_nonneg hnn
    have hcongr_int : (p : Int) ∣ ((y : Int) * (inv : Int) - 1) := by
      rw [hinv_mod]
      have hdiv : (p : Int) * (s / (p : Int)) + s % (p : Int) = s := Int.mul_ediv_add_emod s (p : Int)
      have hbez' : (1 : Int) = (y : Int) * s + (p : Int) * t := by
        simpa [Int.ofNat_eq_natCast] using hbez
      refine ⟨-((y : Int) * (s / (p : Int)) + t), ?_⟩
      have hsub : s % (p : Int) = s - (p : Int) * (s / (p : Int)) := by omega
      rw [hsub, hbez']
      have h1 : (y : Int) * ((p : Int) * (s / (p : Int))) = (p : Int) * ((y : Int) * (s / (p : Int))) := by
        rw [Int.mul_left_comm]
      simp only [Int.mul_sub, Int.mul_neg, Int.mul_add, h1]
      omega
    let u : Nat := (x * inv) % p
    have hu_sq : p ∣ u * u + 1 := by
      rcases hsum with ⟨k, hk⟩
      have hcast : ((x * x + y * y : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Int.ofNat hk
      have h1 : (p : Int) ∣ ((x : Int) * (x : Int) + (y : Int) * (y : Int)) := by
        refine ⟨(k : Int), ?_⟩
        simpa [Int.ofNat_eq_natCast] using hcast
      have h2 : (p : Int) ∣ (((x : Int) * (inv : Int)) * ((x : Int) * (inv : Int)) +
          ((y : Int) * (inv : Int)) * ((y : Int) * (inv : Int))) := by
        rcases h1 with ⟨k1, hk1⟩
        refine ⟨k1 * (inv : Int) * (inv : Int), ?_⟩
        have hl : ((x : Int) * (inv : Int)) * ((x : Int) * (inv : Int)) +
            ((y : Int) * (inv : Int)) * ((y : Int) * (inv : Int)) =
            ((x : Int) * (x : Int) + (y : Int) * (y : Int)) * ((inv : Int) * (inv : Int)) := by
          have t1 : ((x : Int) * (inv : Int)) * ((x : Int) * (inv : Int)) =
              ((x : Int) * (x : Int)) * ((inv : Int) * (inv : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (inv : Int) (x : Int) (inv : Int), ← Int.mul_assoc]
          have t2 : ((y : Int) * (inv : Int)) * ((y : Int) * (inv : Int)) =
              ((y : Int) * (y : Int)) * ((inv : Int) * (inv : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (inv : Int) (y : Int) (inv : Int), ← Int.mul_assoc]
          rw [t1, t2, ← Int.add_mul]
        rw [hl, hk1, Int.mul_assoc, Int.mul_assoc]
      have h3 : (p : Int) ∣ (((y : Int) * (inv : Int)) * ((y : Int) * (inv : Int)) - 1) := by
        rcases hcongr_int with ⟨k1, hk1⟩
        refine ⟨k1 * ((y : Int) * (inv : Int) + 1), ?_⟩
        let w : Int := (y : Int) * (inv : Int)
        have hd : w * w - 1 = (w - 1) * (w + 1) := by
          simp only [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
        change w * w - 1 = (p : Int) * (k1 * (w + 1))
        rw [hd, hk1, Int.mul_assoc]
      have h4 : (p : Int) ∣ (((x : Int) * (inv : Int)) * ((x : Int) * (inv : Int)) + 1) := by
        rcases h2 with ⟨k2, hk2⟩
        rcases h3 with ⟨k3, hk3⟩
        refine ⟨k2 - k3, ?_⟩
        rw [Int.mul_sub, ← hk2, ← hk3]
        omega
      have hu_eq : (u : Int) = ((x : Int) * (inv : Int)) % (p : Int) := by
        dsimp only [u]
        have hm : (((x * inv) % p : Nat) : Int) = ((x * inv : Nat) : Int) % (p : Int) :=
          Int.natCast_emod (x * inv) p
        rw [hm]
        simp [Int.natCast_mul]
      have h5 : (p : Int) ∣ ((u : Int) * (u : Int) + 1) := by
        have hq : (p : Int) * (((x : Int) * (inv : Int)) / (p : Int)) +
            ((x : Int) * (inv : Int)) % (p : Int) = (x : Int) * (inv : Int) :=
          Int.mul_ediv_add_emod _ _
        rw [← hu_eq] at hq
        rcases h4 with ⟨k4, hk4⟩
        let q := ((x : Int) * (inv : Int)) / (p : Int)
        have hq' : (p : Int) * q + (u : Int) = (x : Int) * (inv : Int) := hq
        refine ⟨k4 - (p : Int) * q * q - 2 * q * (u : Int), ?_⟩
        rw [← hq'] at hk4
        have hcomm : (u : Int) * ((p : Int) * q) = (p : Int) * (q * (u : Int)) := by
          rw [Int.mul_comm, Int.mul_assoc]
        have hsq : ((p : Int) * q + (u : Int)) * ((p : Int) * q + (u : Int)) =
            (p : Int) * ((p : Int) * q * q + 2 * q * (u : Int)) + (u : Int) * (u : Int) := by
          have c1 : (p : Int) * q * ((p : Int) * q) = (p : Int) * ((p : Int) * q * q) := by
            rw [Int.mul_assoc, Int.mul_left_comm q (p : Int) q, ← Int.mul_assoc (p : Int) q q]
          have c2 : (p : Int) * q * (u : Int) = (p : Int) * (q * (u : Int)) := Int.mul_assoc _ _ _
          have c3 : (p : Int) * (2 * q * (u : Int)) = 2 * ((p : Int) * (q * (u : Int))) := by
            rw [Int.mul_assoc 2 q (u : Int), Int.mul_left_comm (p : Int) 2 (q * (u : Int))]
          simp only [Int.add_mul, Int.mul_add, c1, c2, hcomm, c3]
          omega
        rw [hsq] at hk4
        simp only [Int.mul_sub, Int.mul_add] at hk4 ⊢
        omega
      have h5' : Int.ofNat p ∣ Int.ofNat (u * u + 1) := by
        simpa [Int.ofNat_eq_natCast] using h5
      exact Int.ofNat_dvd.mp h5'
    exact not_sq_neg_one_mod_prime_3mod4 p hp hp3 u hu_sq

/-- A symmetric `2 × 2` matrix `[[x, y], [y, z]]` over `𝔽_p = Fin p`. -/
structure Sym2 (p : Nat) where
  x : Fin p
  y : Fin p
  z : Fin p
  deriving DecidableEq, Repr

def Sym2.traceMod {p : Nat} (M : Sym2 p) : Nat := (M.x.val + M.z.val) % p
def Sym2.detZeroMod {p : Nat} (M : Sym2 p) : Prop := (M.x.val * M.z.val) % p = (M.y.val * M.y.val) % p
def Sym2.isZero {p : Nat} (M : Sym2 p) : Prop := M.x.val = 0 ∧ M.y.val = 0 ∧ M.z.val = 0
def Sym2.isRank1 {p : Nat} (M : Sym2 p) : Prop := ¬ M.isZero ∧ M.detZeroMod

theorem mo298064_infinite_family_p_mod4_eq3 (p : Nat) (hp : IsPrime p) (hp3 : p % 4 = 3)
    (a : Fin p) (ha : a.val ≠ 0) :
    (∀ M : Sym2 p, M.isRank1 → M.traceMod ≠ 0) ∧
    (∃ M : Sym2 p, M.isRank1 ∧ M.traceMod = a.val) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  constructor
  · intro M hrank htr
    unfold Sym2.isRank1 Sym2.detZeroMod Sym2.isZero at hrank
    unfold Sym2.traceMod at htr
    have htr_dvd : p ∣ M.x.val + M.z.val := Nat.dvd_of_mod_eq_zero htr
    have hsq : p ∣ M.x.val * M.x.val + M.y.val * M.y.val := by
      have hdet := hrank.2
      have h1 : (M.x.val * M.x.val + M.y.val * M.y.val) % p =
          (M.x.val * M.x.val + M.x.val * M.z.val) % p := by
        rw [Nat.add_mod, ← hdet, ← Nat.add_mod]
      have h2 : M.x.val * M.x.val + M.x.val * M.z.val = M.x.val * (M.x.val + M.z.val) := by
        rw [Nat.mul_add]
      rw [Nat.dvd_iff_mod_eq_zero, h1, h2]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans htr_dvd (Nat.dvd_mul_left _ _))
    have hxy := sum_two_squares_mod_prime_3mod4_zero p hp hp3 M.x.val M.y.val M.x.isLt M.y.isLt hsq
    have hz0 : M.z.val = 0 := by
      rw [hxy.1, Nat.zero_add] at htr_dvd
      cases hv : M.z.val with
      | zero => rfl
      | succ _ =>
        rw [hv] at htr_dvd
        have hlt := M.z.isLt
        have := Nat.le_of_dvd (by omega) htr_dvd
        omega
    exact hrank.1 ⟨hxy.1, hxy.2, hz0⟩
  · refine ⟨⟨a, ⟨0, hp_pos⟩, ⟨0, hp_pos⟩⟩, ?_, ?_⟩
    · refine ⟨fun h => ha h.1, ?_⟩
      simp [Sym2.detZeroMod]
    · simp [Sym2.traceMod, Nat.mod_eq_of_lt a.isLt]

/-- Count of symmetric `2 × 2` matrices over `𝔽_p` of exact rank `t` and trace `a`. -/
def countSym2 (p t a : Nat) : Nat :=
  (List.range p).foldl (fun acc x =>
    (List.range p).foldl (fun acc y =>
      (List.range p).foldl (fun acc z =>
        let tr := (x + z) % p
        let det0 := (x * z) % p == (y * y) % p
        let rk := if x == 0 && y == 0 && z == 0 then 0 else if det0 then 1 else 2
        if rk == t && tr == a then acc + 1 else acc) acc) acc) 0

def sym3RankMod (p x00 x01 x02 x11 x12 x22 : Nat) : Nat :=
  if x00 == 0 && x01 == 0 && x02 == 0 && x11 == 0 && x12 == 0 && x22 == 0 then 0
  else
    let m00 := (x11 * x22 + p * p - (x12 * x12) % p) % p
    let m01 := (x01 * x22 + p * p - (x12 * x02) % p) % p
    let m02 := (x01 * x12 + p * p - (x11 * x02) % p) % p
    let m11 := (x00 * x22 + p * p - (x02 * x02) % p) % p
    let m12 := (x00 * x12 + p * p - (x01 * x02) % p) % p
    let m22 := (x00 * x11 + p * p - (x01 * x01) % p) % p
    if m00 == 0 && m01 == 0 && m02 == 0 && m11 == 0 && m12 == 0 && m22 == 0 then 1
    else
      let det := (x00 * m00 + x02 * m02 + p * p - (x01 * m01) % p) % p
      if det == 0 then 2 else 3

/-- Sum over a fixed `(x00, x11)` slice of symmetric `3 × 3` matrices over `𝔽_p`. -/
def countSym3Slice (p t a x00 x11 : Nat) : Nat :=
  let all := List.range p
  all.foldl (fun acc x01 =>
    all.foldl (fun acc x02 =>
      all.foldl (fun acc x12 =>
        all.foldl (fun acc x22 =>
          let tr := (x00 + x11 + x22) % p
          let rk := sym3RankMod p x00 x01 x02 x11 x12 x22
          if rk == t && tr == a then acc + 1 else acc) acc) acc) acc) 0

def countSym3 (p t a : Nat) : Nat :=
  let all := List.range p
  all.foldl (fun acc x00 =>
    all.foldl (fun acc x11 => acc + countSym3Slice p t a x00 x11) acc) 0

set_option maxRecDepth 4096 in
theorem finite_nondegenerate_counterexamples :
    countSym2 2 1 0 = 1 ∧ countSym2 2 1 1 = 2 ∧
    countSym3 2 3 0 = 12 ∧ countSym3 2 3 1 = 16 ∧
    countSym3 3 1 0 = 8 ∧ countSym3 3 1 1 = 9 ∧ countSym3 3 1 2 = 9 ∧
    countSym2 5 2 0 = 16 ∧ countSym2 5 2 1 = 21 := by
  decide

end LTSAudit.SymMatrixTraceRank
