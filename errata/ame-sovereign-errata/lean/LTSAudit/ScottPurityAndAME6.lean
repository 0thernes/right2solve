module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSAudit.GaussianInt

/-!
# Chain B: General Scott Purity Lower Bound & Explicit 6-Qubit `AME(6, 2)` Perfect Tensor (`W_5`)

Zero-Mathlib, zero-`Classical.choice` quantum entanglement core complementing our Mathlib
bridge proofs of the four unsolved `OpenQuantumProblem35` LTS reduction steps.
-/

@[expose] public section

namespace LTSAudit.ScottPurityAndAME6

open LTSAudit

def sumInt : {N : Nat} → (Fin N → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumInt (fun i => f i.succ)

theorem sumInt_nonneg : ∀ {N : Nat} (f : Fin N → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ sumInt f
  | 0, _, _ => Int.le_refl 0
  | _ + 1, f, hf => by
    unfold sumInt
    have h0 : 0 ≤ f 0 := hf 0
    have hrest : 0 ≤ sumInt (fun i => f i.succ) := sumInt_nonneg _ (fun i => hf i.succ)
    omega

theorem sumInt_eq_zero_iff : ∀ {N : Nat} (f : Fin N → Int),
    (∀ i, 0 ≤ f i) → (sumInt f = 0 ↔ ∀ i, f i = 0)
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, f, hf => by
    constructor
    · intro hsum i
      unfold sumInt at hsum
      have h0 : 0 ≤ f 0 := hf 0
      have hrest : 0 ≤ sumInt (fun j => f j.succ) := sumInt_nonneg _ (fun j => hf j.succ)
      have hf0 : f 0 = 0 := by omega
      have hrest0 : sumInt (fun j => f j.succ) = 0 := by omega
      have ih := (sumInt_eq_zero_iff (fun j => f j.succ) (fun j => hf j.succ)).mp hrest0
      refine Fin.cases hf0 ih i
    · intro hall
      unfold sumInt
      have h0 : f 0 = 0 := hall 0
      have hrest : sumInt (fun j => f j.succ) = 0 :=
        (sumInt_eq_zero_iff (fun j => f j.succ) (fun j => hf j.succ)).mpr (fun j => hall j.succ)
      omega

theorem sumInt_add : ∀ {N : Nat} (f g : Fin N → Int),
    sumInt (fun i => f i + g i) = sumInt f + sumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumInt
    rw [sumInt_add]
    dsimp only
    omega

theorem sumInt_sub : ∀ {N : Nat} (f g : Fin N → Int),
    sumInt (fun i => f i - g i) = sumInt f - sumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumInt
    rw [sumInt_sub]
    dsimp only
    omega

theorem sumInt_mul_left : ∀ {N : Nat} (c : Int) (f : Fin N → Int),
    sumInt (fun i => c * f i) = c * sumInt f
  | 0, _, _ => by simp [sumInt]
  | _ + 1, c, f => by
    unfold sumInt
    rw [sumInt_mul_left, Int.mul_add]

theorem sumInt_const : ∀ {N : Nat} (c : Int),
    sumInt (fun _ : Fin N => c) = Int.ofNat N * c
  | 0, _ => by simp [sumInt]
  | n + 1, c => by
    unfold sumInt
    rw [sumInt_const]
    have h : Int.ofNat (n + 1) = Int.ofNat n + 1 := by simp [Int.ofNat_eq_natCast]
    rw [h, Int.add_mul]
    dsimp only
    omega

theorem sumInt_single : ∀ {N : Nat} (i : Fin N) (v : Int),
    sumInt (fun j : Fin N => if i = j then v else 0) = v
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, v => by
    refine Fin.cases ?_ ?_ i
    · unfold sumInt
      simp only [↓reduceIte]
      have hrest : sumInt (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then v else 0) = 0 := by
        have hzero : (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then v else 0) = fun _ => 0 := by
          funext j
          have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          simp [hne]
        rw [hzero, sumInt_const]
        simp
      omega
    · intro k
      unfold sumInt
      have hne : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
      simp only [hne, ↓reduceIte]
      have hrew : (fun j : Fin n => if k.succ = j.succ then v else 0) =
          (fun j : Fin n => if k = j then v else 0) := by
        funext j
        by_cases hkj : k = j
        · subst hkj; simp
        · have : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
          simp [hkj, this]
      rw [hrew, sumInt_single k v]
      omega

/-- **General Scaled Scott Purity Identity (exact over `ℤ[i]` for ANY `N ≥ 1`):**
`∑_{i,j} |N * ρ_{ij} - T * δ_{ij}|^2 = N * (N * ∑_{i,j} |ρ_{ij}|^2 - T^2)`. -/
theorem scott_purity_frobenius_identity {N : Nat} (ρ : Fin N → Fin N → GInt)
    (hdiag_real : ∀ i, (ρ i i).im = 0) :
    let T : Int := sumInt (fun i => (ρ i i).re)
    let Nz : Int := Int.ofNat N
    sumInt (fun i => sumInt (fun j =>
      GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0))) =
      Nz * (Nz * sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j))) - T * T) := by
  intro T Nz
  have hinner : ∀ i : Fin N,
      sumInt (fun j => GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0)) =
        Nz * Nz * sumInt (fun j => GInt.normSq (ρ i j)) - 2 * Nz * T * (ρ i i).re + T * T := by
    intro i
    have hpt : ∀ j : Fin N,
        GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0) =
          Nz * Nz * GInt.normSq (ρ i j) +
            (if i = j then T * T - 2 * Nz * T * (ρ i i).re else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        have him : (ρ i i).im = 0 := hdiag_real i
        simp only [↓reduceIte]
        let r := (ρ i i).re
        change ((Nz * r - 0 * (ρ i i).im) - T) * ((Nz * r - 0 * (ρ i i).im) - T) +
            ((Nz * (ρ i i).im + 0 * r) - 0) * ((Nz * (ρ i i).im + 0 * r) - 0) =
          Nz * Nz * (r * r + (ρ i i).im * (ρ i i).im) + (T * T - 2 * Nz * T * r)
        rw [him]
        simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
        have t1 : (Nz * r) * (Nz * r) = Nz * Nz * (r * r) := by
          rw [Int.mul_assoc, Int.mul_left_comm r Nz r, ← Int.mul_assoc]
        have t2 : (Nz * r) * T = Nz * T * r := Int.mul_right_comm Nz r T
        have t3 : T * (Nz * r) = Nz * T * r := by rw [Int.mul_comm, t2]
        have t4 : 2 * Nz * T * r = 2 * (Nz * T * r) := by
          rw [Int.mul_assoc 2, Int.mul_assoc 2]
        simp only [Int.sub_mul, Int.mul_sub, t1, t2, t3, t4]
        omega
      · simp only [hij, ↓reduceIte]
        let r := (ρ i j).re
        let m := (ρ i j).im
        change ((Nz * r - 0 * m) - 0) * ((Nz * r - 0 * m) - 0) +
            ((Nz * m + 0 * r) - 0) * ((Nz * m + 0 * r) - 0) =
          Nz * Nz * (r * r + m * m) + 0
        simp only [Int.zero_mul, Int.sub_zero, Int.add_zero]
        have t1 : (Nz * r) * (Nz * r) = Nz * Nz * (r * r) := by
          rw [Int.mul_assoc, Int.mul_left_comm r Nz r, ← Int.mul_assoc]
        have t2 : (Nz * m) * (Nz * m) = Nz * Nz * (m * m) := by
          rw [Int.mul_assoc, Int.mul_left_comm m Nz m, ← Int.mul_assoc]
        rw [t1, t2, ← Int.mul_add]
    have hsum : sumInt (fun j => GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0)) =
        sumInt (fun j => Nz * Nz * GInt.normSq (ρ i j) +
          (if i = j then T * T - 2 * Nz * T * (ρ i i).re else 0)) := by
      congr 1; funext j; exact hpt j
    rw [hsum, sumInt_add, sumInt_mul_left, sumInt_single]
    omega
  have houter : sumInt (fun i => sumInt (fun j =>
      GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0))) =
      sumInt (fun i =>
        (Nz * Nz * sumInt (fun j => GInt.normSq (ρ i j)) + T * T) - 2 * Nz * T * (ρ i i).re) := by
    congr 1; funext i; rw [hinner i]; omega
  rw [houter, sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_const, sumInt_mul_left]
  change (Nz * Nz) * sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j))) + Nz * (T * T) -
      2 * Nz * T * T =
    Nz * (Nz * sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j))) - T * T)
  have h2 : 2 * Nz * T * T = 2 * (Nz * (T * T)) := by
    rw [Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_assoc Nz]
  rw [Int.mul_sub, ← Int.mul_assoc Nz Nz, h2]
  omega

/-- **General Scott Purity Lower Bound & Equality Characterization (Zero `Classical.choice`!):** -/
theorem scott_purity_bound_and_equality {N : Nat} (hN : 1 ≤ N) (ρ : Fin N → Fin N → GInt)
    (hdiag_real : ∀ i, (ρ i i).im = 0) :
    let T : Int := sumInt (fun i => (ρ i i).re)
    let Nz : Int := Int.ofNat N
    let P : Int := sumInt (fun i => sumInt (fun j => GInt.normSq (ρ i j)))
    T * T ≤ Nz * P ∧
    (Nz * P = T * T ↔ ∀ i j : Fin N, GInt.ofInt Nz * ρ i j = if i = j then GInt.ofInt T else 0) := by
  intro T Nz P
  have hid := scott_purity_frobenius_identity ρ hdiag_real
  dsimp only at hid
  have hNz_pos : 0 < Nz := by
    change 0 < (N : Int)
    omega
  have hfrob_nn : 0 ≤ sumInt (fun i => sumInt (fun j =>
      GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0))) := by
    apply sumInt_nonneg; intro i; apply sumInt_nonneg; intro j; exact GInt.normSq_nonneg _
  have hprod_nn : 0 ≤ Nz * (Nz * P - T * T) := by
    rw [← hid]
    exact hfrob_nn
  have hdiff_nn : 0 ≤ Nz * P - T * T := by
    by_cases h : 0 ≤ Nz * P - T * T
    · exact h
    · have hneg : Nz * P - T * T < 0 := by omega
      have : Nz * (Nz * P - T * T) < 0 := Int.mul_neg_of_pos_of_neg hNz_pos hneg
      omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hzero : sumInt (fun i => sumInt (fun j =>
        GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0))) = 0 := by
      rw [hid]
      change Nz * (Nz * P - T * T) = 0
      rw [heq]; simp
    have hrow0 := (sumInt_eq_zero_iff _ (fun i => sumInt_nonneg _ (fun j => GInt.normSq_nonneg _))).mp hzero
    intro i j
    have hent0 := (sumInt_eq_zero_iff _ (fun j' => GInt.normSq_nonneg _)).mp (hrow0 i) j
    have hsub0 := (GInt.normSq_eq_zero_iff _).mp hent0
    have hre : (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else (0 : GInt)).re = 0 :=
      congrArg GInt.re hsub0
    have him : (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else (0 : GInt)).im = 0 :=
      congrArg GInt.im hsub0
    simp only [HSub.hSub, Sub.sub, GInt.sub] at hre him
    generalize GInt.ofInt Nz * ρ i j = A at hre him ⊢
    generalize (if i = j then GInt.ofInt T else (0 : GInt)) = B at hre him ⊢
    cases A with | mk are aim =>
    cases B with | mk bre bim =>
    change are - bre = 0 at hre
    change aim - bim = 0 at him
    congr 1 <;> omega
  · intro hall
    have hzero : sumInt (fun i => sumInt (fun j =>
        GInt.normSq (GInt.ofInt Nz * ρ i j - if i = j then GInt.ofInt T else 0))) = 0 := by
      rw [sumInt_eq_zero_iff _ (fun i => sumInt_nonneg _ (fun j => GInt.normSq_nonneg _))]
      intro i
      rw [sumInt_eq_zero_iff _ (fun j => GInt.normSq_nonneg _)]
      intro j
      rw [hall i j]
      cases (if i = j then GInt.ofInt T else (0 : GInt)) with | mk re im =>
      change (re - re) * (re - re) + (im - im) * (im - im) = 0
      simp only [Int.sub_self, Int.mul_zero, Int.add_zero]
    rw [hid] at hzero
    change Nz * (Nz * P - T * T) = 0 at hzero
    cases Int.mul_eq_zero.mp hzero with
    | inl hN0 => omega
    | inr hdiff0 => omega

/-- The 10 edges of the 5-wheel graph `W_5` on 6 qubits `{0, 1, 2, 3, 4, 5}`. -/
def w5Edges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]

/-- Pure `Nat` bit extraction `(x / 2^i) % 2` (zero bitwise-axiom dependency!). -/
def bitAt (x i : Nat) : Nat := (x / (2 ^ i)) % 2

/-- Pure `Nat` 6-bit XOR (zero bitwise-axiom dependency!). -/
def xor6 (x a : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => acc + ((bitAt x i + bitAt a i) % 2) * (2 ^ i)) 0

def w5Amp (x : Nat) : Int :=
  let parity := w5Edges.foldl (fun acc (u, v) => acc + bitAt x u * bitAt x v) 0
  if parity % 2 == 0 then 1 else -1

def all20Cuts : List (List Nat × List Nat) :=
  let all6 := [0, 1, 2, 3, 4, 5]
  let rec choose3 : List Nat → List (List Nat)
    | [] => []
    | a :: rest =>
      let pairs :=
        let rec choose2 : List Nat → List (List Nat)
          | [] => []
          | b :: r2 => (r2.map (fun c => [b, c])) ++ choose2 r2
        choose2 rest
      (pairs.map (fun p => a :: p)) ++ choose3 rest
  (choose3 all6).map (fun s => (s, all6.filter (fun i => !(s.contains i))))

def putBitsNat : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | q :: qs, bits, idx => bitAt bits idx * (2 ^ q) + putBitsNat qs bits (idx + 1)

def mergeCut (s sc : List Nat) (u v : Nat) : Nat :=
  putBitsNat s u 0 + putBitsNat sc v 0

def cutGramEntry (s sc : List Nat) (u w : Nat) : Int :=
  (List.range 8).foldl (fun acc v => acc + w5Amp (mergeCut s sc u v) * w5Amp (mergeCut s sc w v)) 0

def isPerfectCut (cut : List Nat × List Nat) : Bool :=
  (List.range 8).all fun u =>
    (List.range 8).all fun w =>
      cutGramEntry cut.1 cut.2 u w == (if u == w then 8 else 0)

theorem w5_norm_sq :
    (List.range 64).foldl (fun acc x => acc + w5Amp x * w5Amp x) 0 = 64 := by
  decide

theorem all20Cuts_length : all20Cuts.length = 20 := by
  decide

set_option maxRecDepth 8192 in
theorem w5_all_20_balanced_cuts_perfect :
    all20Cuts.all isPerfectCut = true := by
  decide

def cutScaledPurity (cut : List Nat × List Nat) : Int :=
  (List.range 8).foldl (fun acc u =>
    (List.range 8).foldl (fun acc2 w =>
      let e := cutGramEntry cut.1 cut.2 u w
      acc2 + e * e) acc) 0

set_option maxRecDepth 8192 in
theorem w5_scott_purity_exact_all_20_cuts :
    all20Cuts.all (fun c => cutScaledPurity c == 512) = true ∧
    all20Cuts.foldl (fun acc c => acc + cutScaledPurity c) 0 = 10240 := by
  decide

def w5PauliExpect (a b : Nat) : Int :=
  (List.range 64).foldl (fun acc x =>
    let zpar := (List.range 6).foldl (fun p i => p + bitAt b i * bitAt x i) 0
    let sign : Int := if zpar % 2 == 0 then 1 else -1
    acc + sign * w5Amp x * w5Amp (xor6 x a)) 0

def pauliWeight6 (a b : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => if bitAt a i == 1 || bitAt b i == 1 then acc + 1 else acc) 0

set_option maxRecDepth 32768 in
theorem w5_all_693_low_weight_paulis_vanish :
    (List.range 64).all (fun a =>
      (List.range 64).all (fun b =>
        let w := pauliWeight6 a b
        if 1 ≤ w && w ≤ 3 then w5PauliExpect a b == 0 else true)) = true := by
  decide

end LTSAudit.ScottPurityAndAME6
