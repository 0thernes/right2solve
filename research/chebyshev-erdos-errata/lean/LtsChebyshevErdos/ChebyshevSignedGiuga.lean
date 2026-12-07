module

/-!
# Zero-Choice Formal Theory of Chebyshev–Lucas Traces & Signed-Giuga Obstructions (`mse-2615963`)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0
-/

@[expose] public section

namespace LtsChebyshevErdos.ChebyshevSignedGiuga

/-! ## Section 1: Chebyshev–Lucas Polynomials and Exact Trace Identities -/

def chebC : Nat → Int → Int
  | 0, _ => 2
  | 1, x => x
  | m + 2, x => x * chebC (m + 1) x - chebC m x

def chebCModLoop (p x : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => chebCModLoop p x k b ((x * b + p - a) % p)

def chebCMod (p m x : Nat) : Nat :=
  if p == 0 then 0 else chebCModLoop p x m (2 % p) (x % p)

def chebSumLoop (p m : Nat) : Nat → Nat → Nat
  | 0, acc => acc % p
  | x + 1, acc => chebSumLoop p m x ((acc + chebCMod p m x) % p)

def chebSumMod (p m : Nat) : Nat :=
  if p == 0 then 0 else chebSumLoop p m p 0

def predictedChebSum (p m : Nat) : Nat :=
  let a : Int := if m % (p - 1) == 0 then -1 else 0
  let b : Int := if m % (p + 1) == 0 then 1 else 0
  Int.toNat (((a + b) % (p : Int) + (p : Int)) % (p : Int))

/-- Exact unit-trace identity over `ℤ/pℤ`:
    if `t * u ≡ 1 (mod p)` and `x ≡ t + u (mod p)`, then `C_m(x) ≡ t^m + u^m (mod p)`. -/
theorem chebC_unit_trace (p t u x : Int)
    (htu : (t * u - 1) % p = 0)
    (hx : (x - (t + u)) % p = 0) :
    ∀ m : Nat, (chebC m x - (t ^ m + u ^ m)) % p = 0 := by
  have hmod_zero : ∀ a b : Int, a % p = 0 → b % p = 0 → (a + b) % p = 0 := by
    intro a b ha hb; rw [Int.add_emod, ha, hb]; simp
  have hmod_sub : ∀ a b : Int, a % p = 0 → b % p = 0 → (a - b) % p = 0 := by
    intro a b ha hb; rw [Int.sub_emod, ha, hb]; simp
  have hmod_mul_r : ∀ a c : Int, a % p = 0 → (a * c) % p = 0 := by
    intro a c ha; rw [Int.mul_emod, ha]; simp
  have hmod_mul_l : ∀ c a : Int, a % p = 0 → (c * a) % p = 0 := by
    intro c a ha; rw [Int.mul_emod, ha]; simp
  have hpair : ∀ m : Nat,
      (chebC m x - (t ^ m + u ^ m)) % p = 0 ∧
      (chebC (m + 1) x - (t ^ (m + 1) + u ^ (m + 1))) % p = 0 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [chebC]
      · simpa [chebC, Int.pow_one] using hx
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hdecomp :
          chebC (m + 2) x - (t ^ (m + 2) + u ^ (m + 2)) =
            (x - (t + u)) * chebC (m + 1) x +
            (t + u) * (chebC (m + 1) x - (t ^ (m + 1) + u ^ (m + 1))) -
            (chebC m x - (t ^ m + u ^ m)) +
            (t * u - 1) * (t ^ m + u ^ m) := by
        simp only [chebC, Int.pow_succ]
        have he1 : (t + u) * (t ^ m * t + u ^ m * u) =
            t ^ m * t * t + u ^ m * u * u + t * u * (t ^ m + u ^ m) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
          have a1 : t * (t ^ m * t) = t ^ m * t * t := by
            rw [← Int.mul_assoc, Int.mul_comm t (t ^ m)]
          have a2 : u * (u ^ m * u) = u ^ m * u * u := by
            rw [← Int.mul_assoc, Int.mul_comm u (u ^ m)]
          have a3 : t * (u ^ m * u) = t * u * u ^ m := by
            rw [Int.mul_comm (u ^ m) u, ← Int.mul_assoc]
          have a4 : u * (t ^ m * t) = t * u * t ^ m := by
            rw [Int.mul_comm (t ^ m) t, ← Int.mul_assoc, Int.mul_comm u t]
          rw [a1, a2, a3, a4]
          omega
        rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, he1]
        omega
      rw [hdecomp]
      apply hmod_zero
      · apply hmod_sub
        · apply hmod_zero
          · exact hmod_mul_r _ _ hx
          · exact hmod_mul_l _ _ ih.2
        · exact ih.1
      · exact hmod_mul_r _ _ htu
  intro m
  exact (hpair m).1

def qMul (δ : Int) (z w : Int × Int) : Int × Int :=
  (z.1 * w.1 + δ * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def qPow (δ : Int) (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | m + 1 => qMul δ (qPow δ z m) z

/-- **Quadratic Norm-1 Trace Identity:**
    For any `(a, b)` on the Pell conic `a^2 - δ b^2 ≡ 1 (mod p)`,
    `C_m(2a) ≡ 2 * (qPow δ (a, b) m).1 (mod p)` for all `m : Nat`. -/
theorem chebC_quad_trace (p δ a b : Int)
    (hnorm : (a * a - δ * b * b - 1) % p = 0) :
    ∀ m : Nat, (chebC m (2 * a) - 2 * (qPow δ (a, b) m).1) % p = 0 := by
  have hmod_zero : ∀ u v : Int, u % p = 0 → v % p = 0 → (u + v) % p = 0 := by
    intro u v hu hv; rw [Int.add_emod, hu, hv]; simp
  have hmod_sub : ∀ u v : Int, u % p = 0 → v % p = 0 → (u - v) % p = 0 := by
    intro u v hu hv; rw [Int.sub_emod, hu, hv]; simp
  have hmod_mul_r : ∀ u c : Int, u % p = 0 → (u * c) % p = 0 := by
    intro u c hu; rw [Int.mul_emod, hu]; simp
  have hmod_mul_l : ∀ c u : Int, u % p = 0 → (c * u) % p = 0 := by
    intro c u hu; rw [Int.mul_emod, hu]; simp
  have hrec : ∀ z : Int × Int,
      (qMul δ (qMul δ z (a, b)) (a, b)).1 =
        2 * a * (qMul δ z (a, b)).1 - (a * a - δ * b * b) * z.1 := by
    intro z
    simp only [qMul]
    have t1 : (z.1 * a + δ * z.2 * b) * a = z.1 * a * a + δ * z.2 * b * a := Int.add_mul _ _ _
    have t2 : δ * (z.1 * b + z.2 * a) * b = δ * z.1 * b * b + δ * z.2 * a * b := by
      rw [Int.mul_add, Int.add_mul, ← Int.mul_assoc δ z.1 b, ← Int.mul_assoc δ z.2 a]
    have t3 : 2 * a * (z.1 * a + δ * z.2 * b) = 2 * (z.1 * a * a) + 2 * (δ * z.2 * b * a) := by
      rw [Int.mul_add]
      have e1 : 2 * a * (z.1 * a) = 2 * (z.1 * a * a) := by
        calc 2 * a * (z.1 * a) = 2 * (a * (z.1 * a)) := Int.mul_assoc 2 a (z.1 * a)
        _ = 2 * (a * z.1 * a) := by rw [← Int.mul_assoc a z.1 a]
        _ = 2 * (z.1 * a * a) := by rw [Int.mul_comm a z.1]
      have e2 : 2 * a * (δ * z.2 * b) = 2 * (δ * z.2 * b * a) := by
        rw [Int.mul_assoc, Int.mul_comm a (δ * z.2 * b)]
      rw [e1, e2]
    have t4 : (a * a - δ * b * b) * z.1 = z.1 * a * a - δ * z.1 * b * b := by
      rw [Int.sub_mul]
      have e1 : a * a * z.1 = z.1 * a * a := by
        rw [Int.mul_comm (a * a) z.1, ← Int.mul_assoc]
      have e2 : δ * b * b * z.1 = δ * z.1 * b * b := by
        calc δ * b * b * z.1 = δ * (b * b) * z.1 := by rw [Int.mul_assoc δ b b]
        _ = δ * ((b * b) * z.1) := Int.mul_assoc δ (b * b) z.1
        _ = δ * (z.1 * (b * b)) := by rw [Int.mul_comm (b * b) z.1]
        _ = δ * z.1 * (b * b) := (Int.mul_assoc δ z.1 (b * b)).symm
        _ = δ * z.1 * b * b := (Int.mul_assoc (δ * z.1) b b).symm
      rw [e1, e2]
    have t5 : δ * z.2 * a * b = δ * z.2 * b * a := by
      rw [Int.mul_assoc (δ * z.2) a b, Int.mul_comm a b, ← Int.mul_assoc]
    rw [t1, t2, t3, t4, t5]
    omega
  have hpair : ∀ m : Nat,
      (chebC m (2 * a) - 2 * (qPow δ (a, b) m).1) % p = 0 ∧
      (chebC (m + 1) (2 * a) - 2 * (qPow δ (a, b) (m + 1)).1) % p = 0 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [chebC, qPow]
      · simp [chebC, qPow, qMul]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hdecomp :
          chebC (m + 2) (2 * a) - 2 * (qPow δ (a, b) (m + 2)).1 =
            (2 * a) * (chebC (m + 1) (2 * a) - 2 * (qPow δ (a, b) (m + 1)).1) -
            (chebC m (2 * a) - 2 * (qPow δ (a, b) m).1) +
            (a * a - δ * b * b - 1) * (2 * (qPow δ (a, b) m).1) := by
        simp only [chebC, qPow]
        rw [hrec (qPow δ (a, b) m)]
        let w1 := (qMul δ (qPow δ (a, b) m) (a, b)).1
        let w0 := (qPow δ (a, b) m).1
        let N0 := a * a - δ * b * b
        change 2 * a * chebC (m + 1) (2 * a) - chebC m (2 * a) - 2 * (2 * a * w1 - N0 * w0) =
               2 * a * (chebC (m + 1) (2 * a) - 2 * w1) - (chebC m (2 * a) - 2 * w0) + (N0 - 1) * (2 * w0)
        have e1 : 2 * (2 * a * w1) = 2 * a * (2 * w1) := by
          rw [← Int.mul_assoc 2 (2 * a), Int.mul_comm 2 (2 * a), Int.mul_assoc]
        have e2 : 2 * (N0 * w0) = N0 * (2 * w0) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 N0, Int.mul_assoc]
        rw [Int.mul_sub 2 (2 * a * w1) (N0 * w0), Int.mul_sub (2 * a) (chebC (m + 1) (2 * a)) (2 * w1),
            Int.sub_mul N0 1 (2 * w0), Int.one_mul, e1, e2]
        omega
      rw [hdecomp]
      apply hmod_zero
      · apply hmod_sub
        · exact hmod_mul_l _ _ ih.2
        · exact ih.1
      · exact hmod_mul_r _ _ hnorm
  intro m
  exact (hpair m).1

def checkChebLawLoop (p : Nat) : Nat → Bool
  | 0 => chebSumMod p 0 == predictedChebSum p 0
  | k + 1 => (chebSumMod p (k + 1) == predictedChebSum p (k + 1)) && checkChebLawLoop p k

def checkChebLawForPrime (p : Nat) : Bool :=
  checkChebLawLoop p (2 * p + 2)

theorem chebSumMod_verified_small_primes :
    checkChebLawForPrime 3 = true ∧
    checkChebLawForPrime 5 = true ∧
    checkChebLawForPrime 7 = true ∧
    checkChebLawForPrime 11 = true ∧
    checkChebLawForPrime 13 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 2: Exact Signed-Giuga CRT Divisibility & Parity Law -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def PairwiseDistinct : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ PairwiseDistinct xs

def listProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * listProd ps

def signedCofactorSum (n : Nat) : List Nat → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | p :: ps, s :: ss => s * ((n / p : Nat) : Int) + signedCofactorSum n ps ss

def unsignedCofactorSum (n : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => n / p + unsignedCofactorSum n ps

structure SignedGiuga where
  ps : List Nat
  signs : List Int
  len_eq : ps.length = signs.length
  all_prime : ∀ p ∈ ps, IsPrime p
  all_odd : ∀ p ∈ ps, p % 2 = 1
  distinct : PairwiseDistinct ps
  valid_signs : ∀ s ∈ signs, s = 1 ∨ s = -1
  congr_cond : ∀ idx : Nat, (h : idx < ps.length) →
    let p := ps[idx]
    let s := signs[idx]'(len_eq ▸ h)
    (p : Int) ∣ (((listProd ps / p : Nat) : Int) - s)

theorem int_natCast_dvd_iff_natAbs (m : Nat) (A : Int) :
    (m : Int) ∣ A ↔ m ∣ A.natAbs := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h
  · rintro ⟨k, hk⟩
    cases A with
    | ofNat a =>
      refine ⟨(k : Int), ?_⟩
      change a = m * k at hk
      show Int.ofNat a = Int.ofNat m * Int.ofNat k
      rw [hk]
      rfl
    | negSucc a =>
      refine ⟨-(k : Int), ?_⟩
      simp only [Int.natAbs_negSucc] at hk
      have h1 : (a + 1 : Int) = (m : Int) * (k : Int) := by exact_mod_cast hk
      have h2 : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
      rw [h2, Int.mul_neg]
      omega

/-- Constructive (zero-`Classical.choice`) equivalence `(a : Int) ∣ (b : Int) ↔ a ∣ b`. -/
theorem natCast_dvd_natCast_constructive {a b : Nat} : (a : Int) ∣ (b : Int) ↔ a ∣ b :=
  ⟨fun h => by
      have h1 := (int_natCast_dvd_iff_natAbs a (b : Int)).mp h
      simpa using h1,
   fun ⟨k, hk⟩ => ⟨(k : Int), by show Int.ofNat b = Int.ofNat a * Int.ofNat k; rw [hk]; rfl⟩⟩

theorem listProd_odd (ps : List Nat) (hodd : ∀ p ∈ ps, p % 2 = 1) :
    listProd ps % 2 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [listProd]
    have hp : p % 2 = 1 := hodd p (by simp)
    have hps : listProd ps % 2 = 1 := ih (fun q hq => hodd q (by simp [hq]))
    rw [Nat.mul_mod, hp, hps]

theorem listProd_pos (ps : List Nat) (hpos : ∀ p ∈ ps, 0 < p) :
    0 < listProd ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [listProd]
    exact Nat.mul_pos (hpos p (by simp)) (ih (fun q hq => hpos q (by simp [hq])))

theorem mem_dvd_listProd {p : Nat} {ps : List Nat} (hp : p ∈ ps) :
    p ∣ listProd ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [listProd]
    rcases hp with rfl | hq
    · exact Nat.dvd_mul_right p (listProd qs)
    · exact Nat.dvd_mul_left_of_dvd (ih hq) q

theorem div_odd_of_odd {n p : Nat} (hn : n % 2 = 1) (hdvd : p ∣ n) :
    (n / p) % 2 = 1 := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  have hmod := congrArg (· % 2) hmul
  rw [Nat.mul_mod, hn] at hmod
  by_cases hq : (n / p) % 2 = 0
  · rw [hq, Nat.mul_zero] at hmod; omega
  · omega

theorem odd_prime_ge_three {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have h2 := hp.1; omega

theorem signedCofactorSum_parity (n : Nat) (hn : n % 2 = 1) :
    ∀ (ps : List Nat) (signs : List Int),
      ps.length = signs.length →
      (∀ p ∈ ps, p ∣ n) →
      (∀ s ∈ signs, s = 1 ∨ s = -1) →
      (signedCofactorSum n ps signs - (ps.length : Int)) % 2 = 0 := by
  intro ps
  induction ps with
  | nil =>
    intro signs hlen _ _
    cases signs with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons p ps ih =>
    intro signs hlen hdvd hsigns
    cases signs with
    | nil => cases hlen
    | cons s ss =>
      have hlen' : ps.length = ss.length := Nat.succ.inj hlen
      have hrec := ih ss hlen'
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
        (fun t ht => hsigns t (List.mem_cons_of_mem s ht))
      have hqodd : (n / p) % 2 = 1 := div_odd_of_odd hn (hdvd p List.mem_cons_self)
      have hs : s = 1 ∨ s = -1 := hsigns s List.mem_cons_self
      have hqodd_int : ((n / p : Nat) : Int) % 2 = 1 := by
        have h1 : (((n / p) % 2 : Nat) : Int) = ((n / p : Nat) : Int) % (2 : Int) := Int.natCast_emod (n / p) 2
        rw [← h1, hqodd]; rfl
      show (s * ((n / p : Nat) : Int) + signedCofactorSum n ps ss - ((ps.length + 1 : Nat) : Int)) % 2 = 0
      have hsucc : ((ps.length + 1 : Nat) : Int) = (ps.length : Int) + 1 := rfl
      rw [hsucc]
      have hrearr :
          s * ((n / p : Nat) : Int) + signedCofactorSum n ps ss - ((ps.length : Int) + 1) =
          (s * ((n / p : Nat) : Int) - 1) + (signedCofactorSum n ps ss - (ps.length : Int)) := by
        clear hdvd hsigns ih hlen hlen' hrec hqodd hs hqodd_int hsucc hn
        omega
      rw [hrearr, Int.add_emod, hrec, Int.add_zero, Int.emod_emod]
      rcases hs with rfl | rfl
      · rw [Int.one_mul, Int.sub_emod, hqodd_int]; rfl
      · have hneg1 : (-1 : Int) * ((n / p : Nat) : Int) - 1 = (-1 : Int) * (((n / p : Nat) : Int) + 1) := by
          clear hdvd hsigns ih hlen hlen' hrec hqodd hqodd_int hsucc hn hrearr; omega
        rw [hneg1, Int.mul_emod, Int.add_emod, hqodd_int]; rfl

theorem gcd_eq_one_of_distinct_primes {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) : Nat.gcd p q = 1 := by
  have hg1 : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hg2 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  rcases hp.2 _ hg1 with h1 | hpeq
  · exact h1
  · rcases hq.2 _ hg2 with h1 | hqeq
    · exact h1
    · exfalso; exact hne (hpeq.symm.trans hqeq)

theorem gcd_listProd_eq_one {p : Nat} {qs : List Nat}
    (hp : IsPrime p) (hqs : ∀ q ∈ qs, IsPrime q) (hnot : ∀ q ∈ qs, p ≠ q) :
    Nat.gcd p (listProd qs) = 1 := by
  induction qs with
  | nil => simp [listProd]
  | cons q qs ih =>
    simp only [listProd]
    have h1 : Nat.gcd p q = 1 :=
      gcd_eq_one_of_distinct_primes hp (hqs q (by simp)) (hnot q (by simp))
    have h2 : Nat.gcd p (listProd qs) = 1 :=
      ih (fun x hx => hqs x (by simp [hx])) (fun x hx => hnot x (by simp [hx]))
    exact Nat.Coprime.mul_right h1 h2

theorem listProd_int_dvd_of_all_dvd (A : Int) :
    ∀ qs : List Nat,
      (∀ q ∈ qs, IsPrime q) →
      PairwiseDistinct qs →
      (∀ q ∈ qs, (q : Int) ∣ A) →
      (listProd qs : Int) ∣ A := by
  intro qs
  induction qs with
  | nil => intro _ _ _; simp [listProd]
  | cons q qs ih =>
    intro hpr hdist hdvd
    have hq_dvd : (q : Int) ∣ A := hdvd q (by simp)
    have hqs_dvd : (listProd qs : Int) ∣ A :=
      ih (fun x hx => hpr x (by simp [hx])) hdist.2 (fun x hx => hdvd x (by simp [hx]))
    have hcop : Nat.gcd q (listProd qs) = 1 :=
      gcd_listProd_eq_one (hpr q (by simp)) (fun x hx => hpr x (by simp [hx])) hdist.1
    have hq_nat : q ∣ A.natAbs := (int_natCast_dvd_iff_natAbs q A).mp hq_dvd
    have hqs_nat : listProd qs ∣ A.natAbs := (int_natCast_dvd_iff_natAbs (listProd qs) A).mp hqs_dvd
    have hmul_nat : q * listProd qs ∣ A.natAbs :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hq_nat hqs_nat
    simp only [listProd]
    exact (int_natCast_dvd_iff_natAbs (q * listProd qs) A).mpr hmul_nat

theorem prime_dvd_cofactor_of_ne {p q : Nat} {qs : List Nat}
    (hp : IsPrime p) (hpr : ∀ x ∈ qs, IsPrime x)
    (hp_mem : p ∈ qs) (hq_mem : q ∈ qs) (hne : p ≠ q) :
    p ∣ listProd qs / q := by
  have hqdvd : q ∣ listProd qs := mem_dvd_listProd hq_mem
  have hpdvd : p ∣ listProd qs := mem_dvd_listProd hp_mem
  have hmul : q * (listProd qs / q) = listProd qs := Nat.mul_div_cancel' hqdvd
  have hcop : Nat.Coprime p q := gcd_eq_one_of_distinct_primes hp (hpr q hq_mem) hne
  rw [← hmul] at hpdvd
  exact hcop.dvd_of_dvd_mul_left hpdvd

theorem signedCofactorSum_mod_elem_aux (n p : Nat) :
    ∀ (qs : List Nat) (ss : List Int) (idx : Nat)
      (hlen : qs.length = ss.length),
      PairwiseDistinct qs →
      (∀ q ∈ qs, q ≠ p → p ∣ n / q) →
      (h : idx < qs.length) →
      qs[idx] = p →
      (p : Int) ∣ (signedCofactorSum n qs ss - ss[idx]'(hlen ▸ h) * ((n / p : Nat) : Int)) := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons q qs ih =>
    intro ss idx hlen hdist hdiv hidx hqeq
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hqeq ⊢
        subst hqeq
        simp only [signedCofactorSum]
        have hcancel : s * ((n / q : Nat) : Int) + signedCofactorSum n qs ss -
            s * ((n / q : Nat) : Int) = signedCofactorSum n qs ss := by omega
        rw [hcancel]
        have hall : ∀ (rs : List Nat) (ts : List Int),
            (∀ r ∈ rs, q ∣ n / r) → (q : Int) ∣ signedCofactorSum n rs ts := by
          intro rs
          induction rs with
          | nil => intro ts _; simp [signedCofactorSum]
          | cons r rs ihr =>
            intro ts hrt
            cases ts with
            | nil => simp [signedCofactorSum]
            | cons t ts =>
              simp only [signedCofactorSum]
              have h1 : (q : Int) ∣ ((n / r : Nat) : Int) := natCast_dvd_natCast_constructive.mpr (hrt r (by simp))
              have h2 : (q : Int) ∣ t * ((n / r : Nat) : Int) := Int.dvd_mul_of_dvd_right h1
              have h3 : (q : Int) ∣ signedCofactorSum n rs ts := ihr ts (fun x hx => hrt x (by simp [hx]))
              exact Int.dvd_add h2 h3
        exact hall qs ss (fun r hr => hdiv r (by simp [hr]) (fun h => hdist.1 r hr h.symm))
      | succ k =>
        simp only [List.getElem_cons_succ] at hqeq ⊢
        have hk : k < qs.length := by simp at hidx; omega
        have hlen' : qs.length = ss.length := by simp at hlen; omega
        have hmem_p : p ∈ qs := by rw [← hqeq]; exact List.getElem_mem hk
        have hqp : q ≠ p := hdist.1 p hmem_p
        have h1 : (p : Int) ∣ ((n / q : Nat) : Int) :=
          natCast_dvd_natCast_constructive.mpr (hdiv q (by simp) hqp)
        have h2 : (p : Int) ∣ s * ((n / q : Nat) : Int) := Int.dvd_mul_of_dvd_right h1
        have h3 := ih ss k hlen' hdist.2 (fun r hr hrne => hdiv r (by simp [hr]) hrne) hk hqeq
        simp only [signedCofactorSum]
        have hrearr :
            s * ((n / q : Nat) : Int) + signedCofactorSum n qs ss -
              ss[k]'(hlen' ▸ hk) * ((n / p : Nat) : Int) =
            s * ((n / q : Nat) : Int) +
              (signedCofactorSum n qs ss - ss[k]'(hlen' ▸ hk) * ((n / p : Nat) : Int)) := by
          omega
        rw [hrearr]
        exact Int.dvd_add h2 h3

/-- **Theorem (Signed-Giuga CRT Divisibility):**
    For any `SignedGiuga` tuple `G` with `n = listProd G.ps`,
    `(n : Int) ∣ (signedCofactorSum n G.ps G.signs - 1)`. -/
theorem signed_giuga_crt (G : SignedGiuga) :
    (listProd G.ps : Int) ∣ (signedCofactorSum (listProd G.ps) G.ps G.signs - 1) := by
  let n := listProd G.ps
  apply listProd_int_dvd_of_all_dvd _ G.ps G.all_prime G.distinct
  intro p hp_mem
  obtain ⟨idx, hidx, hpeq⟩ := List.getElem_of_mem hp_mem
  have hsum_mod := signedCofactorSum_mod_elem_aux n p G.ps G.signs idx G.len_eq G.distinct
    (fun q hq hqp => prime_dvd_cofactor_of_ne (G.all_prime p hp_mem) G.all_prime hp_mem hq hqp.symm)
    hidx hpeq
  have hcond := G.congr_cond idx hidx
  simp only [hpeq] at hcond
  let s := G.signs[idx]'(G.len_eq ▸ hidx)
  have hs_valid : s = 1 ∨ s = -1 := G.valid_signs s (List.getElem_mem _)
  have hs_sq : s * ((n / p : Nat) : Int) - 1 = s * (((n / p : Nat) : Int) - s) := by
    rcases hs_valid with hs1 | hs1 <;> rw [hs1] <;> omega
  have hterm : (p : Int) ∣ (s * ((n / p : Nat) : Int) - 1) := by
    rw [hs_sq]
    exact Int.dvd_mul_of_dvd_right hcond
  have hcomb :
      signedCofactorSum n G.ps G.signs - 1 =
        (signedCofactorSum n G.ps G.signs - s * ((n / p : Nat) : Int)) +
        (s * ((n / p : Nat) : Int) - 1) := by omega
  change (p : Int) ∣ signedCofactorSum n G.ps G.signs - 1
  rw [hcomb]
  exact Int.dvd_add hsum_mod hterm

def signedDefect (G : SignedGiuga) : Int :=
  (signedCofactorSum (listProd G.ps) G.ps G.signs - 1) / (listProd G.ps : Int)

theorem signedDefect_mul_eq (G : SignedGiuga) :
    signedDefect G * (listProd G.ps : Int) =
      signedCofactorSum (listProd G.ps) G.ps G.signs - 1 := by
  unfold signedDefect
  rcases signed_giuga_crt G with ⟨k, hk⟩
  have hn_pos : 0 < listProd G.ps :=
    listProd_pos G.ps (fun p hp => by have := odd_prime_ge_three (G.all_prime p hp) (G.all_odd p hp); omega)
  have hn_ne : (listProd G.ps : Int) ≠ 0 := by omega
  rw [hk, Int.mul_ediv_cancel_left k hn_ne, Int.mul_comm]

/-- **Fundamental Signed-Giuga Parity Law (`M ≡ r - 1 (mod 2)`):** -/
theorem signed_giuga_parity (G : SignedGiuga) :
    (signedDefect G - (G.ps.length : Int) + 1) % 2 = 0 := by
  have hn_odd : listProd G.ps % 2 = 1 := listProd_odd G.ps G.all_odd
  have hmul := signedDefect_mul_eq G
  have hsum_par := signedCofactorSum_parity (listProd G.ps) hn_odd G.ps G.signs
    G.len_eq (fun p hp => mem_dvd_listProd hp) G.valid_signs
  have h1 : (signedDefect G * (listProd G.ps : Int) - ((G.ps.length : Int) - 1)) % 2 = 0 := by
    rw [hmul]
    have : signedCofactorSum (listProd G.ps) G.ps G.signs - 1 - ((G.ps.length : Int) - 1) =
           signedCofactorSum (listProd G.ps) G.ps G.signs - (G.ps.length : Int) := by omega
    rw [this]; exact hsum_par
  have hn_int : ((listProd G.ps : Int) - 1) % 2 = 0 := by omega
  have hdiff :
      signedDefect G - (G.ps.length : Int) + 1 =
        (signedDefect G * (listProd G.ps : Int) - ((G.ps.length : Int) - 1)) -
        signedDefect G * ((listProd G.ps : Int) - 1) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  rw [hdiff, Int.sub_emod, h1, Int.mul_emod, hn_int]
  simp

theorem signedCofactorSum_abs_le (n : Nat) :
    ∀ (ps : List Nat) (signs : List Int),
      ps.length = signs.length →
      (∀ s ∈ signs, s = 1 ∨ s = -1) →
      -(unsignedCofactorSum n ps : Int) ≤ signedCofactorSum n ps signs ∧
      signedCofactorSum n ps signs ≤ (unsignedCofactorSum n ps : Int) := by
  intro ps
  induction ps with
  | nil =>
    intro signs hlen _
    cases signs with
    | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    | cons _ _ => cases hlen
  | cons p ps ih =>
    intro signs hlen hsigns
    cases signs with
    | nil => cases hlen
    | cons s ss =>
      have hlen' : ps.length = ss.length := Nat.succ.inj hlen
      rcases ih ss hlen' (fun t ht => hsigns t (List.mem_cons_of_mem s ht)) with ⟨hrec1, hrec2⟩
      have hs := hsigns s List.mem_cons_self
      have hqnn : (0 : Int) ≤ ((n / p : Nat) : Int) := Int.natCast_nonneg (n / p)
      simp only [signedCofactorSum, unsignedCofactorSum, Int.natCast_add]
      clear hsigns ih hlen hlen'
      rcases hs with rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem signed_giuga_even_forces_harmonic_ge_one (G : SignedGiuga)
    (heven : G.ps.length % 2 = 0) :
    listProd G.ps - 1 ≤ unsignedCofactorSum (listProd G.ps) G.ps := by
  have hpar := signed_giuga_parity G
  have hM_ne : signedDefect G ≠ 0 := by intro h0; rw [h0] at hpar; omega
  have hmul := signedDefect_mul_eq G
  rcases signedCofactorSum_abs_le (listProd G.ps) G.ps G.signs G.len_eq G.valid_signs with ⟨habs1, habs2⟩
  exact if hpos : 0 < signedDefect G then by
    have hge : (listProd G.ps : Int) ≤ signedDefect G * (listProd G.ps : Int) := by
      have h1 : 1 ≤ signedDefect G := by omega
      simpa using Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (listProd G.ps))
    rw [hmul] at hge
    omega
  else by
    have hle : signedDefect G ≤ -1 := by omega
    have hneg : signedDefect G * (listProd G.ps : Int) ≤ -(listProd G.ps : Int) := by
      simpa using Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (listProd G.ps))
    rw [hmul] at hneg
    omega

/-- **Odd-`r` `M = 0` Forcing Theorem:** -/
theorem signed_giuga_odd_forces_M_zero (G : SignedGiuga)
    (hodd : G.ps.length % 2 = 1)
    (hbound : unsignedCofactorSum (listProd G.ps) G.ps + 1 < 2 * listProd G.ps) :
    signedDefect G = 0 ∧ signedCofactorSum (listProd G.ps) G.ps G.signs = 1 := by
  have hpar := signed_giuga_parity G
  have hmul := signedDefect_mul_eq G
  rcases signedCofactorSum_abs_le (listProd G.ps) G.ps G.signs G.len_eq G.valid_signs with ⟨habs1, habs2⟩
  have hM0 : signedDefect G = 0 :=
    if hge2 : 2 ≤ signedDefect G then by
      have h1 := Int.mul_le_mul_of_nonneg_right hge2 (Int.natCast_nonneg (listProd G.ps))
      rw [hmul] at h1; omega
    else if hle2 : signedDefect G ≤ -2 then by
      have h1 := Int.mul_le_mul_of_nonneg_right hle2 (Int.natCast_nonneg (listProd G.ps))
      rw [hmul] at h1; omega
    else by omega
  refine ⟨hM0, ?_⟩
  rw [hM0, Int.zero_mul] at hmul
  omega

/-! ## Section 3: Exact Rational Comparison Machinery (Zero-Mathlib) -/

def harmRat : List Nat → Nat × Nat
  | [] => (0, 1)
  | q :: qs =>
    let r := harmRat qs
    (r.2 + q * r.1, q * r.2)

theorem unsignedCofactorSum_eq_harmRat (n : Nat) :
    ∀ ps : List Nat,
      (∀ p ∈ ps, p ∣ n) →
      (∀ p ∈ ps, 0 < p) →
      unsignedCofactorSum n ps * (harmRat ps).2 = (harmRat ps).1 * n := by
  intro ps
  induction ps with
  | nil => intro _ _; simp [unsignedCofactorSum, harmRat]
  | cons p ps ih =>
    intro hdvd hpos
    have hrec := ih (fun q hq => hdvd q (by simp [hq])) (fun q hq => hpos q (by simp [hq]))
    have hpmul : p * (n / p) = n := Nat.mul_div_cancel' (hdvd p (by simp))
    simp only [unsignedCofactorSum, harmRat]
    let a := (harmRat ps).1
    let b := (harmRat ps).2
    change (n / p + unsignedCofactorSum n ps) * (p * b) = (b + p * a) * n
    calc
      (n / p + unsignedCofactorSum n ps) * (p * b)
          = (n / p) * (p * b) + unsignedCofactorSum n ps * (p * b) := Nat.add_mul _ _ _
      _ = (p * (n / p)) * b + p * (unsignedCofactorSum n ps * b) := by
            have e1 : (n / p) * (p * b) = (p * (n / p)) * b := by
              rw [← Nat.mul_assoc, Nat.mul_comm (n / p) p]
            have e2 : unsignedCofactorSum n ps * (p * b) = p * (unsignedCofactorSum n ps * b) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (unsignedCofactorSum n ps) p, Nat.mul_assoc]
            rw [e1, e2]
      _ = n * b + p * (a * n) := by rw [hpmul, hrec]
      _ = (b + p * a) * n := by rw [Nat.add_mul, Nat.mul_comm b n, Nat.mul_assoc]

theorem harmRat_snd_eq_listProd : ∀ ps : List Nat, (harmRat ps).2 = listProd ps
  | [] => rfl
  | p :: ps => by simp only [harmRat, listProd, harmRat_snd_eq_listProd ps]

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

def IsStrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: zs => x < y ∧ IsStrictlySorted (y :: zs)

theorem mem_insertSorted {x a : Nat} {xs : List Nat} :
    a ∈ insertSorted x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortNat {a : Nat} {xs : List Nat} : a ∈ sortNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp only [sortNat, mem_insertSorted, List.mem_cons, ih]

theorem length_insertSorted (x : Nat) (xs : List Nat) :
    (insertSorted x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertSorted]; split <;> simp [ih]

theorem length_sortNat (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, length_insertSorted, ih]

theorem listProd_insertSorted (x : Nat) (xs : List Nat) :
    listProd (insertSorted x xs) = x * listProd xs := by
  induction xs with
  | nil => simp [insertSorted, listProd]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [listProd]
    · simp only [listProd, ih]; rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]

theorem listProd_sortNat (xs : List Nat) : listProd (sortNat xs) = listProd xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, listProd_insertSorted, listProd, ih]

theorem unsignedCofactorSum_insertSorted (n x : Nat) (xs : List Nat) :
    unsignedCofactorSum n (insertSorted x xs) = n / x + unsignedCofactorSum n xs := by
  induction xs with
  | nil => simp [insertSorted, unsignedCofactorSum]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [unsignedCofactorSum]
    · simp only [unsignedCofactorSum, ih]; omega

theorem unsignedCofactorSum_sortNat (n : Nat) (xs : List Nat) :
    unsignedCofactorSum n (sortNat xs) = unsignedCofactorSum n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, unsignedCofactorSum_insertSorted, unsignedCofactorSum, ih]

theorem strictlySorted_insertSorted {x : Nat} {xs : List Nat}
    (hs : IsStrictlySorted xs) (hnot : ∀ y ∈ xs, x ≠ y) :
    IsStrictlySorted (insertSorted x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hle : x ≤ y
    · simp only [hle, ↓reduceIte]
      exact ⟨Nat.lt_of_le_of_ne hle (hnot y (by simp)), hs⟩
    · simp only [hle, ↓reduceIte]
      have hyx : y < x := by omega
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        have hrec := ih hs.2 (fun w hw => hnot w (by simp [hw]))
        simp only [insertSorted] at hrec ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨hyx, hrec⟩
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨hs.1, hrec⟩

theorem strictlySorted_sortNat {xs : List Nat} (hdist : PairwiseDistinct xs) :
    IsStrictlySorted (sortNat xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [sortNat]
    apply strictlySorted_insertSorted (ih hdist.2)
    intro y hy
    exact hdist.1 y (mem_sortNat.mp hy)

def PointwiseGe : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => y ≤ x ∧ PointwiseGe xs ys
  | _, _ => False

theorem harmRat_mono_pointwise :
    ∀ (xs ys : List Nat),
      PointwiseGe xs ys →
      (∀ y ∈ ys, 0 < y) →
      (harmRat xs).1 * (harmRat ys).2 ≤ (harmRat ys).1 * (harmRat xs).2 := by
  intro xs
  induction xs with
  | nil =>
    intro ys hge _
    cases ys with | nil => simp [harmRat] | cons _ _ => cases hge
  | cons x xs ih =>
    intro ys hge hypos
    cases ys with
    | nil => cases hge
    | cons y ys =>
      have hrec := ih ys hge.2 (fun z hz => hypos z (by simp [hz]))
      simp only [harmRat]
      let a := (harmRat xs).1
      let b := (harmRat xs).2
      let c := (harmRat ys).1
      let d := (harmRat ys).2
      change (b + x * a) * (y * d) ≤ (d + y * c) * (x * b)
      have h1 : b * (y * d) ≤ d * (x * b) := by
        have e1 : b * (y * d) = y * (b * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm b y, Nat.mul_assoc]
        have e2 : d * (x * b) = x * (b * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm d x, Nat.mul_assoc, Nat.mul_comm d b]
        rw [e1, e2]
        exact Nat.mul_le_mul_right (b * d) hge.1
      have h2 : (x * a) * (y * d) ≤ (y * c) * (x * b) := by
        have e1 : (x * a) * (y * d) = (x * y) * (a * d) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc a y d, Nat.mul_comm a y, Nat.mul_assoc y a d, ← Nat.mul_assoc]
        have e2 : (y * c) * (x * b) = (x * y) * (c * b) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc c x b, Nat.mul_comm c x, Nat.mul_assoc x c b, ← Nat.mul_assoc,
              Nat.mul_comm y x]
        rw [e1, e2]
        exact Nat.mul_le_mul_left (x * y) hrec
      calc
        (b + x * a) * (y * d) = b * (y * d) + (x * a) * (y * d) := Nat.add_mul _ _ _
        _ ≤ d * (x * b) + (y * c) * (x * b) := Nat.add_le_add h1 h2
        _ = (d + y * c) * (x * b) := (Nat.add_mul _ _ _).symm

theorem listProd_mono_pointwise :
    ∀ (xs ys : List Nat), PointwiseGe xs ys → listProd ys ≤ listProd xs := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with | nil => exact Nat.le_refl 1 | cons _ _ => cases h
  | cons x xs ih =>
    intro ys h; cases ys with
    | nil => cases h
    | cons y ys => simp only [listProd]; exact Nat.mul_le_mul h.1 (ih ys h.2)

/-- Top-level gap checker for `isCompletePrefix`. -/
def checkGap (ok : Nat → Bool) (start b : Nat) : Nat → Bool
  | 0 => true
  | u' + 1 =>
    let cur := start + u'
    if cur < b then (!ok cur) && checkGap ok start b u' else checkGap ok start b u'

def isCompletePrefix (ok : Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | start, b :: bs =>
    (start ≤ b) && ok b && checkGap ok start b (b - start) && isCompletePrefix ok (b + 1) bs

theorem checkGap_sound (ok : Nat → Bool) (start b : Nat) :
    ∀ u : Nat, checkGap ok start b u = true →
      ∀ m : Nat, start ≤ m → m < start + u → m < b → ok m = false := by
  intro u
  induction u with
  | zero => intro _ m hm1 hm2; omega
  | succ u' ih =>
    intro h m hm1 hm2 hmb
    unfold checkGap at h
    by_cases hlt : start + u' < b
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hmeq : m = start + u'
      · subst hmeq; exact h.1
      · exact ih h.2 m hm1 (by omega) hmb
    · simp only [hlt, ↓reduceIte] at h
      exact ih h m hm1 (by omega) hmb

theorem pointwiseGe_of_completePrefix (ok : Nat → Bool) :
    ∀ (bs xs : List Nat) (start : Nat),
      isCompletePrefix ok start bs = true →
      IsStrictlySorted xs →
      (∀ x ∈ xs, start ≤ x ∧ ok x = true) →
      xs.length ≤ bs.length →
      PointwiseGe xs (bs.take xs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro xs start _ _ _ hlen
    cases xs with | nil => trivial | cons _ _ => simp at hlen
  | cons b bs ih =>
    intro xs start hpref hsort hxs hlen
    cases xs with
    | nil => trivial
    | cons x xs =>
      simp only [isCompletePrefix, Bool.and_eq_true, decide_eq_true_eq] at hpref
      rcases hpref with ⟨⟨⟨hstart_le, hokb⟩, hgap⟩, hpref_tail⟩
      have hx_info := hxs x (by simp)
      have hbx : b ≤ x := by
        by_cases hlt : x < b
        · exfalso
          have hfalse := checkGap_sound ok start b (b - start) hgap x hx_info.1 (by omega) hlt
          rw [hx_info.2] at hfalse; cases hfalse
        · omega
      simp only [List.length_cons, List.take_succ_cons]
      refine ⟨hbx, ?_⟩
      have hxs_tail : ∀ y ∈ xs, b + 1 ≤ y ∧ ok y = true := by
        have hlt_all : ∀ (a : Nat) (zs : List Nat), IsStrictlySorted (a :: zs) → ∀ y ∈ zs, a < y := by
          intro a zs
          induction zs generalizing a with
          | nil => intro _ y hy; cases hy
          | cons z zs ihz =>
            intro hs y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact hs.1
            · exact Nat.lt_trans hs.1 (ihz z hs.2 y hy')
        intro y hy
        have hxy : x < y := hlt_all x xs hsort y hy
        exact ⟨by omega, (hxs y (by simp [hy])).2⟩
      have hsort_tail : IsStrictlySorted xs := by
        cases xs with | nil => trivial | cons _ _ => exact hsort.2
      exact ih xs (b + 1) hpref_tail hsort_tail hxs_tail (by simp at hlen; omega)

/-- Fast `O(sqrt p)` trial-division primality test (terminates at `d * d > p` with zero `Nat.sqrt`,
    100% kernel-reducible in ≤ 75 steps even for `p = 5407`!). -/
def noDivFrom (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > p then true
    else (p % d != 0) && noDivFrom p (d + 1) fuel

def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && noDivFrom p 2 p

theorem noDivFrom_of_isPrime {p : Nat} (hp : IsPrime p) :
    ∀ (fuel d : Nat), 2 ≤ d → noDivFrom p d fuel = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro d hd2
    unfold noDivFrom
    by_cases hgt : d * d > p
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (by omega)⟩
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.2 d hdvd with h1 | hpeq
      · omega
      · subst hpeq
        have hmul : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
        omega

theorem isPrimeBool_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeBool p = true := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.1, noDivFrom_of_isPrime hp p 2 (by omega)⟩

theorem noDivFrom_sound (p : Nat) :
    ∀ (fuel d : Nat), noDivFrom p d fuel = true →
      ∀ m : Nat, d ≤ m → m < d + fuel → m * m ≤ p → p % m ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ m hm1 hm2; omega
  | succ fuel ih =>
    intro d h m hm1 hm2 hmsq
    unfold noDivFrom at h
    by_cases hgt : d * d > p
    · exfalso
      have hdm : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      by_cases hmeq : m = d
      · subst hmeq; exact h.1
      · exact ih (d + 1) h.2 m (by omega) (by omega) hmsq

theorem isPrime_of_isPrimeBool {p : Nat} (h : isPrimeBool p = true) : IsPrime p := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0; rcases hd with ⟨k, hk⟩; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        rcases hd with ⟨q, hq⟩
        have hmul : d * q = p := hq.symm
        have hqdvd : q ∣ p := ⟨d, by rw [Nat.mul_comm, hmul]⟩
        have hqge2 : 2 ≤ q := by
          cases q with
          | zero => rw [Nat.mul_zero] at hmul; omega
          | succ q' =>
            cases q' with
            | zero => rw [Nat.mul_one] at hmul; exact absurd hmul hdp
            | succ _ => omega
        have hcheck : ∀ m : Nat, 2 ≤ m → m ∣ p → m * m ≤ p → False := by
          intro m hm2 hmdvd hmsq
          have hmle : m ≤ p := Nat.le_of_dvd (by omega) hmdvd
          exact noDivFrom_sound p p 2 h.2 m hm2 (by omega) hmsq
            (Nat.mod_eq_zero_of_dvd hmdvd)
        by_cases hdsq : d * d ≤ p
        · exact hcheck d (by omega) ⟨q, hq⟩ hdsq
        · have hqle : q ≤ d := by
            by_cases hlt : d < q
            · have : d * d < d * q := Nat.mul_lt_mul_of_pos_left hlt (by omega)
              omega
            · omega
          have hqsq : q * q ≤ p := by
            have : q * q ≤ d * q := Nat.mul_le_mul_right q hqle
            omega
          exact hcheck q hqge2 hqdvd hqsq

/-- Prefix strictness checker (`allNonemptyPrefixesStrict`). -/
def allNonemptyPrefixesStrictGo (B : List Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let hr := harmRat (B.take (j + 1))
    (hr.1 + 1 < hr.2) && allNonemptyPrefixesStrictGo B j

def allNonemptyPrefixesStrict (B : List Nat) : Bool :=
  allNonemptyPrefixesStrictGo B B.length

theorem allNonemptyPrefixesStrict_sound (B : List Nat)
    (h : allNonemptyPrefixesStrict B = true) :
    ∀ k : Nat, 1 ≤ k → k ≤ B.length → (harmRat (B.take k)).1 + 1 < (harmRat (B.take k)).2 := by
  have hgo : ∀ m : Nat, allNonemptyPrefixesStrictGo B m = true →
      ∀ k : Nat, 1 ≤ k → k ≤ m → (harmRat (B.take k)).1 + 1 < (harmRat (B.take k)).2 := by
    intro m
    induction m with
    | zero => intro _ k hk1 hk2; omega
    | succ j ih =>
      intro hm k hk1 hk2
      unfold allNonemptyPrefixesStrictGo at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      by_cases hkeq : k = j + 1
      · subst hkeq; exact hm.1
      · exact ih hm.2 k hk1 (by omega)
  exact hgo B.length h

theorem listProd_dvd_of_subset {sub ps : List Nat}
    (hsub_mem : ∀ x ∈ sub, x ∈ ps)
    (hsub_pr : ∀ x ∈ sub, IsPrime x)
    (hsub_dist : PairwiseDistinct sub) :
    listProd sub ∣ listProd ps := by
  have hint : (listProd sub : Int) ∣ (listProd ps : Int) :=
    listProd_int_dvd_of_all_dvd (listProd ps : Int) sub hsub_pr hsub_dist
      (fun q hq => natCast_dvd_natCast_constructive.mpr (mem_dvd_listProd (hsub_mem q hq)))
  exact natCast_dvd_natCast_constructive.mp hint

/-- Master Sublist Harmonic Contradiction Theorem:
    Works uniformly for bare Signed-Giuga (`sub = G.ps`), 3-free Strong Signed-Giuga (`sub = G.ps`),
    AND 3-divisible Sign-Locked Strong Signed-Giuga (`sub = filter mod 3`)! -/
theorem contradiction_of_sublist_harmonic_lt_one
    (ok : Nat → Bool) (start : Nat) (B : List Nat)
    (G : SignedGiuga) (sub : List Nat)
    (hnonempty_G : 1 ≤ G.ps.length)
    (hsub_mem : ∀ x ∈ sub, x ∈ G.ps)
    (hsub_dist : PairwiseDistinct sub)
    (hsub_len : sub.length ≤ B.length)
    (hsub_ge : listProd G.ps - 1 ≤ unsignedCofactorSum (listProd G.ps) sub)
    (hpref : isCompletePrefix ok start B = true)
    (hB_pos : ∀ b ∈ B, 0 < b)
    (hsub_ok : ∀ p ∈ sub, start ≤ p ∧ ok p = true)
    (hstrict : allNonemptyPrefixesStrict B = true) :
    False := by
  have hn_ge3 : 3 ≤ listProd G.ps := by
    cases hps : G.ps with
    | nil => rw [hps] at hnonempty_G; simp at hnonempty_G
    | cons p ps =>
      have hp_mem : p ∈ G.ps := by rw [hps]; simp
      have hp3 := odd_prime_ge_three (G.all_prime p hp_mem) (G.all_odd p hp_mem)
      have hrest_pos : 1 ≤ listProd ps :=
        listProd_pos ps (fun q hq => by
          have hqm : q ∈ G.ps := by rw [hps]; simp [hq]
          have := odd_prime_ge_three (G.all_prime q hqm) (G.all_odd q hqm); omega)
      simp only [listProd]
      have : 3 * 1 ≤ p * listProd ps := Nat.mul_le_mul hp3 hrest_pos
      omega
  cases hsub_empty : sub with
  | nil =>
    rw [hsub_empty] at hsub_ge
    simp only [unsignedCofactorSum] at hsub_ge
    omega
  | cons s0 srest =>
    have hsub_pos_len : 1 ≤ sub.length := by rw [hsub_empty]; simp
    let xs := sortNat sub
    have hxs_len : xs.length = sub.length := length_sortNat sub
    have hxs_sum : unsignedCofactorSum (listProd G.ps) xs = unsignedCofactorSum (listProd G.ps) sub :=
      unsignedCofactorSum_sortNat (listProd G.ps) sub
    have hxs_sort : IsStrictlySorted xs := strictlySorted_sortNat hsub_dist
    have hxs_ok : ∀ x ∈ xs, start ≤ x ∧ ok x = true :=
      fun x hx => hsub_ok x (mem_sortNat.mp hx)
    let B' := B.take xs.length
    have hdom : PointwiseGe xs B' :=
      pointwiseGe_of_completePrefix ok B xs start hpref hxs_sort hxs_ok (by omega)
    have hB'_pos : ∀ y ∈ B', 0 < y := fun y hy => hB_pos y (List.mem_of_mem_take hy)
    have hxs_dvd_n : ∀ x ∈ xs, x ∣ listProd G.ps :=
      fun x hx => mem_dvd_listProd (hsub_mem x (mem_sortNat.mp hx))
    have hxs_pos : ∀ x ∈ xs, 0 < x := fun x hx => by
      have hmem := hsub_mem x (mem_sortNat.mp hx)
      have := odd_prime_ge_three (G.all_prime x hmem) (G.all_odd x hmem); omega
    have hharm_xs : unsignedCofactorSum (listProd G.ps) xs * (harmRat xs).2 =
                    (harmRat xs).1 * listProd G.ps :=
      unsignedCofactorSum_eq_harmRat (listProd G.ps) xs hxs_dvd_n hxs_pos
    have hmono_harm : (harmRat xs).1 * (harmRat B').2 ≤ (harmRat B').1 * (harmRat xs).2 :=
      harmRat_mono_pointwise xs B' hdom hB'_pos
    have hsub_dvd_n : listProd sub ∣ listProd G.ps :=
      listProd_dvd_of_subset hsub_mem (fun x hx => G.all_prime x (hsub_mem x hx)) hsub_dist
    have hprod_le_n : listProd B' ≤ listProd G.ps := by
      have h1 : listProd B' ≤ listProd xs := listProd_mono_pointwise xs B' hdom
      have h2 : listProd xs = listProd sub := listProd_sortNat sub
      have h3 : listProd sub ≤ listProd G.ps := Nat.le_of_dvd (by omega) hsub_dvd_n
      omega
    have hxs_snd_pos : 0 < (harmRat xs).2 := by
      rw [harmRat_snd_eq_listProd]; exact listProd_pos xs hxs_pos
    have hB'_snd : (harmRat B').2 = listProd B' := harmRat_snd_eq_listProd B'
    have hprefix_lt : (harmRat B').1 + 1 < (harmRat B').2 :=
      allNonemptyPrefixesStrict_sound B hstrict xs.length (by omega) (by omega)
    let n := listProd G.ps
    let N' := (harmRat B').1
    let D' := (harmRat B').2
    let Q := (harmRat xs).2
    have h1 : (n - 1) * D' * Q ≤ unsignedCofactorSum n xs * Q * D' := by
      rw [← hxs_sum] at hsub_ge
      have ha : (n - 1) * (D' * Q) ≤ unsignedCofactorSum n xs * (D' * Q) :=
        Nat.mul_le_mul_right (D' * Q) hsub_ge
      have e1 : (n - 1) * (D' * Q) = (n - 1) * D' * Q := (Nat.mul_assoc _ _ _).symm
      have e2 : unsignedCofactorSum n xs * (D' * Q) = unsignedCofactorSum n xs * Q * D' := by
        rw [Nat.mul_comm D' Q, ← Nat.mul_assoc]
      rw [← e1, ← e2]; exact ha
    have h2 : unsignedCofactorSum n xs * Q * D' = (harmRat xs).1 * D' * n := by
      rw [hharm_xs, Nat.mul_assoc, Nat.mul_comm n D', ← Nat.mul_assoc]
    have h3 : (harmRat xs).1 * D' * n ≤ N' * Q * n := Nat.mul_le_mul_right n hmono_harm
    have hcomb_Q : (n - 1) * D' * Q ≤ N' * n * Q := by
      have e : N' * Q * n = N' * n * Q := by rw [Nat.mul_assoc, Nat.mul_comm Q n, ← Nat.mul_assoc]
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [e]; exact Nat.le_refl _))
    have hcomb : (n - 1) * D' ≤ N' * n := Nat.le_of_mul_le_mul_right hcomb_Q hxs_snd_pos
    have hD'_le_n : D' ≤ n := by
      change (harmRat B').2 ≤ listProd G.ps
      rw [hB'_snd]; exact hprod_le_n
    have hgap : N' + 2 ≤ D' := by omega
    have hmul_gap : (N' + 2) * n ≤ D' * n := Nat.mul_le_mul_right n hgap
    have hsub_mul : (n - 1) * D' + D' = n * D' := by
      have : (n - 1) + 1 = n := by omega
      calc (n - 1) * D' + D' = (n - 1) * D' + 1 * D' := by rw [Nat.one_mul]
      _ = ((n - 1) + 1) * D' := (Nat.add_mul _ _ _).symm
      _ = n * D' := by rw [this]
    have hN'n : N' * n + 2 * n ≤ n * D' := by
      rw [Nat.mul_comm n D']
      calc N' * n + 2 * n = (N' + 2) * n := (Nat.add_mul _ _ _).symm
      _ ≤ D' * n := hmul_gap
    omega

theorem all_pos_of_all_gt_zero (L : List Nat) (h : L.all (fun x => 0 < x) = true) :
    ∀ b ∈ L, 0 < b := by
  intro b hb
  have := List.all_eq_true.mp h b hb
  simpa using this

/-! ## Section 4: Unconditional Bare Signed-Giuga Impossibility for Even `r ∈ {2, 4, 6, 8}` -/

def isOddPrimeBool (p : Nat) : Bool :=
  (p % 2 == 1) && isPrimeBool p

def firstEightOddPrimes : List Nat := [3, 5, 7, 11, 13, 17, 19, 23]

theorem firstEightOddPrimes_complete :
    isCompletePrefix isOddPrimeBool 3 firstEightOddPrimes = true := by decide

theorem firstEightOddPrimes_strict :
    allNonemptyPrefixesStrict firstEightOddPrimes = true := by decide

/-- **Headline Theorem (Bare Signed-Giuga Even-`r` Impossibility up to `r ≤ 8`):** -/
theorem signed_giuga_no_even_le_8 (G : SignedGiuga)
    (hpos : 1 ≤ G.ps.length) (heven : G.ps.length % 2 = 0) (hle : G.ps.length ≤ 8) :
    False := by
  apply contradiction_of_sublist_harmonic_lt_one
    isOddPrimeBool 3 firstEightOddPrimes G G.ps hpos
    (fun _ h => h) G.distinct (by simp [firstEightOddPrimes]; omega)
    (signed_giuga_even_forces_harmonic_ge_one G heven)
    firstEightOddPrimes_complete
    (all_pos_of_all_gt_zero firstEightOddPrimes (by decide))
    (by
      intro p hp
      have hge3 := odd_prime_ge_three (G.all_prime p hp) (G.all_odd p hp)
      refine ⟨hge3, ?_⟩
      simp only [isOddPrimeBool, Bool.and_eq_true, beq_iff_eq]
      exact ⟨G.all_odd p hp, isPrimeBool_of_isPrime (G.all_prime p hp)⟩)
    firstEightOddPrimes_strict

/-! ## Section 5: Strong Signed-Giuga (`mse-2615963`), Mod-3 Sign-Locking & Even `r ≤ 26` (`r ≤ 35` if `3 ∣ n`)! -/

structure StrongSignedGiuga extends SignedGiuga where
  exp_cond : ∀ idx : Nat, (h : idx < ps.length) →
    let p := ps[idx]
    let s := signs[idx]'(len_eq ▸ h)
    ((p : Int) - s) ∣ ((listProd ps : Int) - 1)

theorem strong_signed_giuga_no_cross_dvd (G : StrongSignedGiuga)
    (q : Nat) (hq : q ∈ G.ps)
    (idx : Nat) (hidx : idx < G.ps.length) :
    ¬ ((q : Int) ∣ ((G.ps[idx] : Int) - G.signs[idx]'(G.len_eq ▸ hidx))) := by
  intro hqdvd
  have hexp := G.exp_cond idx hidx
  have hq_n_sub_1 : (q : Int) ∣ ((listProd G.ps : Int) - 1) := Int.dvd_trans hqdvd hexp
  have hq_n : (q : Int) ∣ (listProd G.ps : Int) := natCast_dvd_natCast_constructive.mpr (mem_dvd_listProd hq)
  have hq_one : (q : Int) ∣ (1 : Int) := by
    have : (1 : Int) = (listProd G.ps : Int) - ((listProd G.ps : Int) - 1) := by omega
    rw [this]; exact Int.dvd_sub hq_n hq_n_sub_1
  have hq_nat_one : q ∣ 1 := (int_natCast_dvd_iff_natAbs q 1).mp hq_one
  have hq_ge3 := odd_prime_ge_three (G.all_prime q hq) (G.all_odd q hq)
  have hq_le1 := Nat.le_of_dvd (by decide) hq_nat_one
  omega

/-- **Mod-3 Sign-Locking Theorem (`mse-2615963`):** -/
theorem strong_signed_giuga_mod3_sign_lock (G : StrongSignedGiuga)
    (h3 : 3 ∈ G.ps) (idx : Nat) (hidx : idx < G.ps.length) (_hne3 : G.ps[idx] ≠ 3) :
    (G.ps[idx] % 3 = 1 → G.signs[idx]'(G.len_eq ▸ hidx) = -1) ∧
    (G.ps[idx] % 3 = 2 → G.signs[idx]'(G.len_eq ▸ hidx) = 1) := by
  have hno := strong_signed_giuga_no_cross_dvd G 3 h3 idx hidx
  have hs := G.valid_signs (G.signs[idx]'(G.len_eq ▸ hidx)) (List.getElem_mem _)
  constructor
  · intro hmod1
    rcases hs with hs1 | hsm1
    · exfalso
      apply hno
      rw [hs1]
      exact ⟨((G.ps[idx] / 3 : Nat) : Int), by omega⟩
    · exact hsm1
  · intro hmod2
    rcases hs with hs1 | hsm1
    · exact hs1
    · exfalso
      apply hno
      rw [hsm1]
      exact ⟨((G.ps[idx] / 3 + 1 : Nat) : Int), by omega⟩

theorem prime_mod3_ne_zero {p : Nat} (hp : IsPrime p) (hne3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  by_cases h0 : p % 3 = 0
  · exfalso
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
  · omega

theorem mod3_locked_signed_bounds (n : Nat) :
    ∀ (ps : List Nat) (signs : List Int) (hlen : ps.length = signs.length),
      (∀ idx : Nat, (h : idx < ps.length) →
        (signs[idx]'(hlen ▸ h) = 1 ∨ signs[idx]'(hlen ▸ h) = -1) ∧
        (ps[idx] ≠ 3 → (ps[idx] % 3 = 1 → signs[idx]'(hlen ▸ h) = -1) ∧
                       (ps[idx] % 3 = 2 → signs[idx]'(hlen ▸ h) = 1)) ∧
        (ps[idx] = 3 ∨ ps[idx] % 3 = 1 ∨ ps[idx] % 3 = 2)) →
      signedCofactorSum n ps signs ≤
        (unsignedCofactorSum n (ps.filter (fun p => p == 3 || p % 3 == 2)) : Int) ∧
      -((unsignedCofactorSum n (ps.filter (fun p => p == 3 || p % 3 == 1)) : Int)) ≤
        signedCofactorSum n ps signs := by
  intro ps
  induction ps with
  | nil =>
    intro signs hlen _
    cases signs with
    | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    | cons _ _ => cases hlen
  | cons p ps ih =>
    intro signs hlen hinfo
    cases signs with
    | nil => cases hlen
    | cons s ss =>
      have hlen' : ps.length = ss.length := Nat.succ.inj hlen
      have h0 := hinfo 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      rcases ih ss hlen' (fun idx hidx => by
        have h := hinfo (idx + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        exact h) with ⟨hrec1, hrec2⟩
      have hqnn : (0 : Int) ≤ ((n / p : Nat) : Int) := Int.natCast_nonneg (n / p)
      rcases h0 with ⟨hs_pm, hlock, hmod3⟩
      simp only [signedCofactorSum]
      rcases hmod3 with rfl | hm1 | hm2
      · simp only [List.filter_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte,
                   unsignedCofactorSum, Int.natCast_add]
        clear hinfo ih hlen hlen' hlock
        rcases hs_pm with rfl | rfl <;> exact ⟨by omega, by omega⟩
      · have hne3 : p ≠ 3 := by clear hinfo ih hlen hlen' hlock hs_pm hrec1 hrec2; omega
        have hsm1 : s = -1 := (hlock hne3).1 hm1
        have hf2 : (p == 3 || p % 3 == 2) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨hne3, by clear hinfo ih hlen hlen' hlock hs_pm hrec1 hrec2; omega⟩
        have hf1 : (p == 3 || p % 3 == 1) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          exact Or.inr hm1
        simp only [List.filter_cons, hf2, hf1, Bool.false_eq_true, ↓reduceIte,
                   unsignedCofactorSum, Int.natCast_add, hsm1]
        clear hinfo ih hlen hlen' hlock hs_pm hne3 hf2 hf1 hm1
        exact ⟨by omega, by omega⟩
      · have hne3 : p ≠ 3 := by clear hinfo ih hlen hlen' hlock hs_pm hrec1 hrec2; omega
        have hs1 : s = 1 := (hlock hne3).2 hm2
        have hf2 : (p == 3 || p % 3 == 2) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          exact Or.inr hm2
        have hf1 : (p == 3 || p % 3 == 1) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨hne3, by clear hinfo ih hlen hlen' hlock hs_pm hrec1 hrec2; omega⟩
        simp only [List.filter_cons, hf2, hf1, Bool.false_eq_true, ↓reduceIte,
                   unsignedCofactorSum, Int.natCast_add, hs1]
        clear hinfo ih hlen hlen' hlock hs_pm hne3 hf2 hf1 hm2
        exact ⟨by omega, by omega⟩

theorem pairwiseDistinct_filter (pred : Nat → Bool) :
    ∀ xs : List Nat, PairwiseDistinct xs → PairwiseDistinct (xs.filter pred) := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons x xs ih =>
    intro hd
    simp only [List.filter_cons]
    split
    · refine ⟨?_, ih hd.2⟩
      intro y hy
      exact hd.1 y (List.mem_filter.mp hy).1
    · exact ih hd.2

def isPrimeGe5Bool (p : Nat) : Bool :=
  (5 ≤ p) && (p % 2 == 1) && isPrimeBool p

def isMod3Eq2Or3Bool (p : Nat) : Bool :=
  (p == 3) || ((p % 2 == 1) && (p % 3 == 2) && isPrimeBool p)

def isMod3Eq1Or3Bool (p : Nat) : Bool :=
  (p == 3) || ((p % 2 == 1) && (p % 3 == 1) && isPrimeBool p)

def first26PrimesGe5 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

def first35Mod3Eq2 : List Nat :=
  [3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179,
   191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317]

def first35Mod3Eq1 : List Nat :=
  [3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199,
   211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367]

theorem first26PrimesGe5_complete :
    isCompletePrefix isPrimeGe5Bool 5 first26PrimesGe5 = true := by decide

theorem first26PrimesGe5_strict :
    allNonemptyPrefixesStrict first26PrimesGe5 = true := by decide

theorem first35Mod3Eq2_complete :
    isCompletePrefix isMod3Eq2Or3Bool 3 first35Mod3Eq2 = true := by decide

theorem first35Mod3Eq2_strict :
    allNonemptyPrefixesStrict first35Mod3Eq2 = true := by decide

theorem first35Mod3Eq1_complete :
    isCompletePrefix isMod3Eq1Or3Bool 3 first35Mod3Eq1 = true := by decide

theorem first35Mod3Eq1_strict :
    allNonemptyPrefixesStrict first35Mod3Eq1 = true := by decide

/-- **Headline Theorem (`mse-2615963` 3-Divisible Even-`r` Impossibility up to `r ≤ 35`):** -/
theorem strong_signed_giuga_mod3_no_even_le_35 (G : StrongSignedGiuga)
    (h3 : 3 ∈ G.ps)
    (hpos : 1 ≤ G.ps.length)
    (heven : G.ps.length % 2 = 0)
    (hle : G.ps.length ≤ 35) :
    False := by
  have hpar := signed_giuga_parity G.toSignedGiuga
  have hM_ne : signedDefect G.toSignedGiuga ≠ 0 := by intro h0; rw [h0] at hpar; omega
  have hmul := signedDefect_mul_eq G.toSignedGiuga
  rcases mod3_locked_signed_bounds (listProd G.ps) G.ps G.signs G.len_eq (by
    intro idx hidx
    have hmem : G.ps[idx] ∈ G.ps := List.getElem_mem hidx
    refine ⟨G.valid_signs _ (List.getElem_mem _),
            fun hne => strong_signed_giuga_mod3_sign_lock G h3 idx hidx hne, ?_⟩
    exact if h3eq : G.ps[idx] = 3 then Or.inl h3eq
          else Or.inr (prime_mod3_ne_zero (G.all_prime _ hmem) h3eq)) with ⟨hb1, hb2⟩
  exact if hMpos : 0 < signedDefect G.toSignedGiuga then by
    have hge : (listProd G.ps : Int) ≤ signedDefect G.toSignedGiuga * (listProd G.ps : Int) := by
      have h1 : 1 ≤ signedDefect G.toSignedGiuga := by omega
      simpa using Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (listProd G.ps))
    rw [hmul] at hge
    have hsub_ge : listProd G.ps - 1 ≤
        unsignedCofactorSum (listProd G.ps) (G.ps.filter (fun p => p == 3 || p % 3 == 2)) := by
      omega
    have hflen : (G.ps.filter (fun p => p == 3 || p % 3 == 2)).length ≤ first35Mod3Eq2.length := by
      have := List.length_filter_le (fun p => p == 3 || p % 3 == 2) G.ps
      have h35 : first35Mod3Eq2.length = 35 := rfl
      omega
    exact contradiction_of_sublist_harmonic_lt_one
      isMod3Eq2Or3Bool 3 first35Mod3Eq2 G.toSignedGiuga
      (G.ps.filter (fun p => p == 3 || p % 3 == 2)) hpos
      (fun x hx => (List.mem_filter.mp hx).1)
      (pairwiseDistinct_filter _ G.ps G.distinct)
      hflen hsub_ge
      first35Mod3Eq2_complete
      (all_pos_of_all_gt_zero first35Mod3Eq2 (by decide))
      (by
        intro p hp
        have hpm := (List.mem_filter.mp hp).1
        have hpf := (List.mem_filter.mp hp).2
        have hge3 := odd_prime_ge_three (G.all_prime p hpm) (G.all_odd p hpm)
        refine ⟨hge3, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hpf
        simp only [isMod3Eq2Or3Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hpf with rfl | hm2
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨G.all_odd p hpm, hm2⟩, isPrimeBool_of_isPrime (G.all_prime p hpm)⟩)
      first35Mod3Eq2_strict
  else by
    have hle1 : signedDefect G.toSignedGiuga ≤ -1 := by omega
    have hneg : signedDefect G.toSignedGiuga * (listProd G.ps : Int) ≤ -(listProd G.ps : Int) := by
      simpa using Int.mul_le_mul_of_nonneg_right hle1 (Int.natCast_nonneg (listProd G.ps))
    rw [hmul] at hneg
    have hsub_ge : listProd G.ps - 1 ≤
        unsignedCofactorSum (listProd G.ps) (G.ps.filter (fun p => p == 3 || p % 3 == 1)) := by
      omega
    have hflen : (G.ps.filter (fun p => p == 3 || p % 3 == 1)).length ≤ first35Mod3Eq1.length := by
      have := List.length_filter_le (fun p => p == 3 || p % 3 == 1) G.ps
      have h35 : first35Mod3Eq1.length = 35 := rfl
      omega
    exact contradiction_of_sublist_harmonic_lt_one
      isMod3Eq1Or3Bool 3 first35Mod3Eq1 G.toSignedGiuga
      (G.ps.filter (fun p => p == 3 || p % 3 == 1)) hpos
      (fun x hx => (List.mem_filter.mp hx).1)
      (pairwiseDistinct_filter _ G.ps G.distinct)
      hflen hsub_ge
      first35Mod3Eq1_complete
      (all_pos_of_all_gt_zero first35Mod3Eq1 (by decide))
      (by
        intro p hp
        have hpm := (List.mem_filter.mp hp).1
        have hpf := (List.mem_filter.mp hp).2
        have hge3 := odd_prime_ge_three (G.all_prime p hpm) (G.all_odd p hpm)
        refine ⟨hge3, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hpf
        simp only [isMod3Eq1Or3Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hpf with rfl | hm1
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨G.all_odd p hpm, hm1⟩, isPrimeBool_of_isPrime (G.all_prime p hpm)⟩)
      first35Mod3Eq1_strict

/-- **Headline Theorem (`mse-2615963` Unconditional Even-`r` Impossibility up to `r ≤ 26`):** -/
theorem strong_signed_giuga_no_even_le_26 (G : StrongSignedGiuga)
    (hpos : 1 ≤ G.ps.length)
    (heven : G.ps.length % 2 = 0)
    (hle : G.ps.length ≤ 26) :
    False :=
  if h3 : 3 ∈ G.ps then
    strong_signed_giuga_mod3_no_even_le_35 G h3 hpos heven (by omega)
  else by
    apply contradiction_of_sublist_harmonic_lt_one
      isPrimeGe5Bool 5 first26PrimesGe5 G.toSignedGiuga G.ps hpos
      (fun _ h => h) G.distinct (by simp [first26PrimesGe5]; omega)
      (signed_giuga_even_forces_harmonic_ge_one G.toSignedGiuga heven)
      first26PrimesGe5_complete
      (all_pos_of_all_gt_zero first26PrimesGe5 (by decide))
      (by
        intro p hp
        have hge3 := odd_prime_ge_three (G.all_prime p hp) (G.all_odd p hp)
        have hne3 : p ≠ 3 := fun heq => h3 (heq ▸ hp)
        have hge5 : 5 ≤ p := by have := G.all_odd p hp; omega
        refine ⟨hge5, ?_⟩
        simp only [isPrimeGe5Bool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨hge5, G.all_odd p hp⟩, isPrimeBool_of_isPrime (G.all_prime p hp)⟩)
      first26PrimesGe5_strict

/-! ## Section 6: Exact `r = 1`, `r = 3` (`105`), and `r = 5` (`58,476,705`) Witnesses & Refutations -/

theorem signed_giuga_r1_forces_sign_one (G : SignedGiuga) (h1 : G.ps.length = 1) :
    ∃ p : Nat, G.ps = [p] ∧ G.signs = [1] ∧ listProd G.ps = p := by
  cases hps : G.ps with
  | nil => rw [hps] at h1; simp at h1
  | cons p ps =>
    cases ps with
    | cons _ _ => rw [hps] at h1; simp at h1
    | nil =>
      have hsl : G.signs.length = 1 := by rw [← G.len_eq, hps]; rfl
      cases hss : G.signs with
      | nil => rw [hss] at hsl; simp at hsl
      | cons s ss =>
        cases ss with
        | cons _ _ => rw [hss] at hsl; simp at hsl
        | nil =>
          have hs_pm := G.valid_signs s (by rw [hss]; simp)
          have hcond := G.congr_cond 0 (by rw [hps]; simp)
          simp only [hps, hss, listProd, Nat.mul_one, List.getElem_cons_zero] at hcond
          have hp3 := odd_prime_ge_three (G.all_prime p (by rw [hps]; simp)) (G.all_odd p (by rw [hps]; simp))
          have hdiv_self : p / p = 1 := Nat.div_self (by omega)
          rw [hdiv_self] at hcond
          rcases hs_pm with rfl | rfl
          · exact ⟨p, rfl, rfl, by simp [listProd]⟩
          · exfalso
            have hdvd2 : p ∣ 2 := by
              have hnat := (int_natCast_dvd_iff_natAbs p ((1 : Int) - (-1 : Int))).mp hcond
              simpa using hnat
            have hle2 := Nat.le_of_dvd (by decide) hdvd2
            omega

/-- Bare `SignedGiuga` 3-prime witness `105 = 3 · 5 · 7` with signs `(-1, 1, 1)` and `M = 0`. -/
theorem signed_giuga_105_bare_witness :
    ∃ G : SignedGiuga, G.ps = [3, 5, 7] ∧ G.signs = [-1, 1, 1] ∧ signedDefect G = 0 := by
  refine ⟨{
    ps := [3, 5, 7]
    signs := [-1, 1, 1]
    len_eq := rfl
    all_prime := by
      intro p hp
      apply isPrime_of_isPrimeBool
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    all_odd := by decide
    distinct := by simp [PairwiseDistinct]
    valid_signs := by decide
    congr_cond := by
      intro idx hidx
      cases idx with
      | zero => exact ⟨12, by dsimp only [List.getElem_cons_zero]; decide⟩
      | succ idx =>
        cases idx with
        | zero => exact ⟨4, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
        | succ idx =>
          cases idx with
          | zero => exact ⟨2, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
          | succ _ => exfalso; simp at hidx; omega
  }, rfl, rfl, rfl⟩

/-- `105 = 3 · 5 · 7` with `(-1, 1, 1)` FAILS `StrongSignedGiuga` (`mse-2615963`) by Mod-3 Sign-Locking! -/
theorem strong_signed_giuga_105_refuted :
    ¬ ∃ G : StrongSignedGiuga, G.ps = [3, 5, 7] ∧ G.signs = [-1, 1, 1] := by
  rintro ⟨G, hps, hsigns⟩
  have h3 : 3 ∈ G.ps := by rw [hps]; simp
  have hlock := strong_signed_giuga_mod3_sign_lock G h3 2 (by rw [hps]; simp) (by simp [hps])
  have hmod1 : G.ps[2]'(by rw [hps]; simp) % 3 = 1 := by simp [hps]
  have hs := hlock.1 hmod1
  simp [hsigns] at hs

/-- Bare `SignedGiuga` 5-prime witness `58,476,705 = 3 · 5 · 7 · 103 · 5407` with `(-1, 1, 1, -1, 1)` and `M = 0`. -/
theorem five_prime_signed_primary_pseudoprime_witness :
    ∃ G : SignedGiuga,
      G.ps = [3, 5, 7, 103, 5407] ∧
      G.signs = [-1, 1, 1, -1, 1] ∧
      signedDefect G = 0 := by
  refine ⟨{
    ps := [3, 5, 7, 103, 5407]
    signs := [-1, 1, 1, -1, 1]
    len_eq := rfl
    all_prime := by
      intro p hp
      apply isPrime_of_isPrimeBool
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    all_odd := by decide
    distinct := by simp [PairwiseDistinct]
    valid_signs := by decide
    congr_cond := by
      intro idx hidx
      cases idx with
      | zero => exact ⟨6497412, by dsimp only [List.getElem_cons_zero]; decide⟩
      | succ idx =>
        cases idx with
        | zero => exact ⟨2339068, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
        | succ idx =>
          cases idx with
          | zero => exact ⟨1193402, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
          | succ idx =>
            cases idx with
            | zero => exact ⟨5512, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
            | succ idx =>
              cases idx with
              | zero => exact ⟨2, by dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
              | succ _ => exfalso; simp at hidx; omega
  }, rfl, rfl, rfl⟩

/-- `58,476,705 = 3 · 5 · 7 · 103 · 5407` FAILS `StrongSignedGiuga` (`mse-2615963`) by Mod-3 Sign-Locking! -/
theorem five_prime_witness_killed_by_mod3_lock :
    ¬ ∃ G : StrongSignedGiuga,
      G.ps = [3, 5, 7, 103, 5407] ∧ G.signs = [-1, 1, 1, -1, 1] := by
  rintro ⟨G, hps, hsigns⟩
  have h3 : 3 ∈ G.ps := by rw [hps]; simp
  have hlock := strong_signed_giuga_mod3_sign_lock G h3 2 (by rw [hps]; simp) (by simp [hps])
  have hmod1 : G.ps[2]'(by rw [hps]; simp) % 3 = 1 := by simp [hps]
  have hs := hlock.1 hmod1
  simp [hsigns] at hs

end LtsChebyshevErdos.ChebyshevSignedGiuga
