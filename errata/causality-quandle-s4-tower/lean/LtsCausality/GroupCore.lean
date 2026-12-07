/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
module

namespace LtsCausality.GroupCore

/-- Constructive zero-Mathlib group typeclass. -/
public class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

infixl:70 " *ᵍ " => Grp.mul
prefix:100 "ι " => Grp.inv

section BasicGroupLaws
variable {G : Type} [Grp G]

public theorem mul_left_cancel {a b c : G} (h : a *ᵍ b = a *ᵍ c) : b = c := by
  have h1 := congrArg (fun x => (ι a) *ᵍ x) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.one_mul] at h1
  exact h1

public theorem mul_right_cancel {a b c : G} (h : a *ᵍ c = b *ᵍ c) : a = b := by
  have h1 := congrArg (fun x => x *ᵍ (ι c)) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one, Grp.mul_one] at h1
  exact h1

public theorem inv_unique {a b : G} (h : a *ᵍ b = Grp.one) : b = ι a := by
  apply mul_left_cancel (a := a)
  rw [h, Grp.mul_inv_cancel]

public theorem inv_one : ι (Grp.one : G) = Grp.one := by
  symm
  exact inv_unique (Grp.one_mul Grp.one)

public theorem inv_inv (a : G) : ι (ι a) = a := by
  symm
  exact inv_unique (Grp.inv_mul_cancel a)

public theorem inv_mul_rev (a b : G) : ι (a *ᵍ b) = (ι b) *ᵍ (ι a) := by
  symm
  apply inv_unique
  rw [Grp.mul_assoc, ← Grp.mul_assoc b (ι b) (ι a), Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_inv_cancel]

public theorem mul_inv_cancel_right (a b : G) : (a *ᵍ b) *ᵍ (ι b) = a := by
  rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]

public theorem inv_mul_cancel_right (a b : G) : (a *ᵍ (ι b)) *ᵍ b = a := by
  rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

public theorem mul_inv_cancel_left (a b : G) : a *ᵍ ((ι a) *ᵍ b) = b := by
  rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]

public theorem inv_mul_cancel_left (a b : G) : (ι a) *ᵍ (a *ᵍ b) = b := by
  rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

/-- Right-conjugation quandle operation `x ▷ y = y⁻¹ x y`. -/
@[expose] public def qconj (x y : G) : G := (ι y) *ᵍ x *ᵍ y

/-- Inverse right-conjugation quandle operation `x ▷⁻¹ y = y x y⁻¹`. -/
@[expose] public def qconji (x y : G) : G := y *ᵍ x *ᵍ (ι y)

public theorem qconj_self (x : G) : qconj x x = x := by
  unfold qconj
  rw [Grp.inv_mul_cancel, Grp.one_mul]

public theorem qconj_qconji (x y : G) : qconj (qconji x y) y = x := by
  unfold qconj qconji
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul,
      Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

public theorem qconji_qconj (x y : G) : qconji (qconj x y) y = x := by
  unfold qconj qconji
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul,
      Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]

public theorem qconj_right_distrib (x y z : G) :
    qconj (qconj x y) z = qconj (qconj x z) (qconj y z) := by
  unfold qconj
  rw [inv_mul_rev, inv_mul_rev, inv_inv]
  repeat rw [Grp.mul_assoc]
  rw [← Grp.mul_assoc z (ι z), Grp.mul_inv_cancel, Grp.one_mul]
  rw [← Grp.mul_assoc z (ι z), Grp.mul_inv_cancel, Grp.one_mul]

public theorem qconj_inj {x1 x2 y : G} (h : qconj x1 y = qconj x2 y) : x1 = x2 := by
  have h1 := congrArg (fun w => qconji w y) h
  rw [qconji_qconj, qconji_qconj] at h1
  exact h1

public theorem qconj_mul (x y z : G) : qconj (x *ᵍ y) z = qconj x z *ᵍ qconj y z := by
  unfold qconj
  calc
    (ι z) *ᵍ (x *ᵍ y) *ᵍ z = ((ι z) *ᵍ x) *ᵍ (y *ᵍ z) := by
      rw [← Grp.mul_assoc (ι z) x y, Grp.mul_assoc ((ι z) *ᵍ x) y z]
    _ = ((ι z) *ᵍ x) *ᵍ ((z *ᵍ (ι z)) *ᵍ (y *ᵍ z)) := by rw [Grp.mul_inv_cancel, Grp.one_mul]
    _ = ((ι z) *ᵍ x *ᵍ z) *ᵍ ((ι z) *ᵍ y *ᵍ z) := by
      rw [Grp.mul_assoc z (ι z) (y *ᵍ z), ← Grp.mul_assoc ((ι z) *ᵍ x) z ((ι z) *ᵍ (y *ᵍ z)),
          ← Grp.mul_assoc (ι z) y z]

public theorem qconj_inv (x y : G) : qconj (ι x) y = ι (qconj x y) := by
  unfold qconj
  rw [inv_mul_rev, inv_mul_rev, inv_inv, Grp.mul_assoc]

public theorem qconj_comp (x y z : G) : qconj (qconj x y) z = qconj x (y *ᵍ z) := by
  unfold qconj
  rw [inv_mul_rev]
  repeat rw [Grp.mul_assoc]

public theorem qconj_eq_self_iff_comm {x y : G} : qconj x y = x ↔ x *ᵍ y = y *ᵍ x := by
  unfold qconj
  constructor
  · intro h
    have h1 := congrArg (fun w => y *ᵍ w) h
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul] at h1
    exact h1
  · intro h
    rw [Grp.mul_assoc, h, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

/-- Group commutator `[a, b] = a⁻¹ b⁻¹ a b`. -/
@[expose] public def comm (a b : G) : G := (ι a) *ᵍ (ι b) *ᵍ a *ᵍ b

public theorem qconj_eq_mul_comm (x g : G) : qconj x g = x *ᵍ comm x g := by
  unfold qconj comm
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]

/-- Constructive membership in the derived subgroup `G' = [G, G]`. -/
public inductive InDerived : G → Prop where
  | one : InDerived Grp.one
  | comm (a b : G) : InDerived (comm a b)
  | mul {x y : G} : InDerived x → InDerived y → InDerived (x *ᵍ y)
  | inv {x : G} : InDerived x → InDerived (ι x)

public theorem inDerived_conj {x : G} (hx : InDerived x) (g : G) : InDerived (qconj x g) := by
  rw [qconj_eq_mul_comm]
  exact InDerived.mul hx (InDerived.comm x g)

/-- Element `z` lies in the center `Z(G)`. -/
@[expose] public def Central (z : G) : Prop := ∀ g : G, z *ᵍ g = g *ᵍ z

/-- `G` is metabelian (`G'' = 1`): every two elements of `G'` commute. -/
@[expose] public def IsMetabelian (G : Type) [Grp G] : Prop :=
  ∀ u v : G, InDerived u → InDerived v → u *ᵍ v = v *ᵍ u

/-- `G` is central-by-metabelian (`[G'', G] = 1`, equivalently `Inn(G) = G/Z(G)` is metabelian). -/
@[expose] public def IsCentralByMetabelian (G : Type) [Grp G] : Prop :=
  ∀ u v : G, InDerived u → InDerived v → Central (comm u v)

public theorem isCentralByMetabelian_of_metabelian (h : IsMetabelian G) :
    IsCentralByMetabelian G := by
  intro u v hu hv g
  have huv : comm u v = Grp.one := by
    unfold comm
    rw [Grp.mul_assoc ((ι u) *ᵍ (ι v)) u v, h u v hu hv,
        Grp.mul_assoc (ι u) (ι v) (v *ᵍ u),
        ← Grp.mul_assoc (ι v) v u, Grp.inv_mul_cancel, Grp.one_mul, Grp.inv_mul_cancel]
  rw [huv, Grp.one_mul, Grp.mul_one]

public theorem qconj_central_mul {z : G} (hz : Central z) (x y : G) :
    qconj x (z *ᵍ y) = qconj x y := by
  rw [← qconj_comp]
  have h2 : qconj x z = x := by
    unfold qconj
    rw [Grp.mul_assoc, ← hz x, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
  rw [h2]

/-- Constructive conjugation subquandle generated by a predicate `S : G → Prop`. -/
public inductive InSubquandle (S : G → Prop) : G → Prop where
  | base {x : G} : S x → InSubquandle S x
  | conj {x y : G} : InSubquandle S x → InSubquandle S y → InSubquandle S (qconj x y)
  | conji {x y : G} : InSubquandle S x → InSubquandle S y → InSubquandle S (qconji x y)

public theorem inSubquandle_mono {S T : G → Prop} (h : ∀ x, S x → InSubquandle T x) :
    ∀ x, InSubquandle S x → InSubquandle T x := by
  intro x hx
  induction hx with
  | base hs => exact h _ hs
  | conj _ _ ihx ihy => exact InSubquandle.conj ihx ihy
  | conji _ _ ihx ihy => exact InSubquandle.conji ihx ihy

end BasicGroupLaws

/-! ## Arbitrary Dihedral Group `Dih n` (`n ≥ 1`, Order `2n`) -/

/-- Element of the dihedral group `D_n` (`n ≥ 1`): `flip = false` is `r^k`, `flip = true` is `f r^k`. -/
public structure Dih (n : Nat) where
  flip : Bool
  rot : Fin n
  deriving DecidableEq, Repr

/-- Group multiplication in `D_n`: `r^a f = f r^{-a}`. -/
public def dihMul {n : Nat} (hn : 0 < n) (a b : Dih n) : Dih n :=
  match a.flip, b.flip with
  | false, false => ⟨false, ⟨(a.rot.val + b.rot.val) % n, Nat.mod_lt _ hn⟩⟩
  | false, true  => ⟨true,  ⟨(b.rot.val + (n - a.rot.val % n)) % n, Nat.mod_lt _ hn⟩⟩
  | true,  false => ⟨true,  ⟨(a.rot.val + b.rot.val) % n, Nat.mod_lt _ hn⟩⟩
  | true,  true  => ⟨false, ⟨(b.rot.val + (n - a.rot.val % n)) % n, Nat.mod_lt _ hn⟩⟩

public def dihOne {n : Nat} (hn : 0 < n) : Dih n := ⟨false, ⟨0, hn⟩⟩

public def dihInv {n : Nat} (hn : 0 < n) (a : Dih n) : Dih n :=
  if a.flip then a
  else ⟨false, ⟨(n - a.rot.val % n) % n, Nat.mod_lt _ hn⟩⟩

private theorem mod_add_sub_cancel {n a b : Nat} (ha : a < n) (hb : b < n) :
    (a + b + (n - a % n)) % n = b := by
  rw [Nat.mod_eq_of_lt ha]
  have h1 : a + b + (n - a) = b + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem mod_sub_add_cancel {n a : Nat} (ha : a < n) :
    (a + (n - a % n)) % n = 0 := by
  rw [Nat.mod_eq_of_lt ha]
  have h1 : a + (n - a) = n := by omega
  rw [h1, Nat.mod_self]

private theorem mod_sub_mod_cancel {n a : Nat} (ha : a < n) :
    ((n - a % n) % n + a) % n = 0 := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_add_mod]
  have h1 : (n - a) + a = n := by omega
  rw [h1, Nat.mod_self]

private theorem dih_assoc_aux {n a b c : Nat} :
    ((b + (n - a)) % n + c) % n = ((b + c) % n + (n - a)) % n := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  have : b + (n - a) + c = b + c + (n - a) := by omega
  rw [this]

private theorem dih_assoc_sub_add {n a b c : Nat} (ha : a < n) (hb : b < n) :
    (c + (n - (a + b) % n)) % n = ((c + (n - b)) % n + (n - a)) % n := by
  rw [Nat.mod_add_mod]
  by_cases hab : a + b < n
  · rw [Nat.mod_eq_of_lt hab]
    have h1 : c + (n - b) + (n - a) = c + (n - (a + b)) + n := by omega
    rw [h1, Nat.add_mod_right]
  · have h2 : (a + b) % n = a + b - n := by
      have hlt : a + b - n < n := by omega
      have hsum : a + b = (a + b - n) + n := by omega
      have hmod := congrArg (fun x => x % n) hsum
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    rw [h2]
    have h3 : c + (n - (a + b - n)) = c + (n - b) + (n - a) := by omega
    rw [h3]

private theorem dih_assoc_sub_sub {n a b c : Nat} (ha : a < n) (hb : b < n) :
    (c + (n - (b + (n - a)) % n)) % n = (c + (n - b) + a) % n := by
  by_cases hba : a ≤ b
  · have h1 : b + (n - a) = (b - a) + n := by omega
    have hlt : b - a < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : c + (n - (b - a)) = c + (n - b) + a := by omega
    rw [h2]
  · have hlt : b + (n - a) < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : c + (n - b) + a = c + (n - (b + (n - a))) + n := by omega
    rw [h2, Nat.add_mod_right]

@[instance_reducible]
public def dihGrp {n : Nat} (hn : 0 < n) : Grp (Dih n) where
  mul := dihMul hn
  one := dihOne hn
  inv := dihInv hn
  mul_assoc := by
    intro ⟨fa, ⟨a, ha⟩⟩ ⟨fb, ⟨b, hb⟩⟩ ⟨fc, ⟨c, _hc⟩⟩
    cases fa <;> cases fb <;> cases fc <;>
      simp only [dihMul, Dih.mk.injEq, Fin.mk.injEq, true_and]
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
      exact dih_assoc_sub_add ha hb
    · rw [Nat.mod_eq_of_lt ha]
      exact dih_assoc_aux
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.mod_lt _ hn), Nat.mod_eq_of_lt hb]
      rw [dih_assoc_sub_sub ha hb, Nat.add_mod_mod]
      have : a + (c + (n - b)) = c + (n - b) + a := by omega
      rw [this]
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
      exact dih_assoc_sub_add ha hb
    · rw [Nat.mod_eq_of_lt ha]
      exact dih_assoc_aux
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.mod_lt _ hn), Nat.mod_eq_of_lt hb]
      rw [dih_assoc_sub_sub ha hb, Nat.add_mod_mod]
      have : a + (c + (n - b)) = c + (n - b) + a := by omega
      rw [this]
  one_mul := by
    intro ⟨fa, ⟨a, ha⟩⟩
    cases fa <;> simp only [dihMul, dihOne, Dih.mk.injEq, Fin.mk.injEq, true_and]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
    · rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  mul_one := by
    intro ⟨fa, ⟨a, ha⟩⟩
    cases fa <;> simp only [dihMul, dihOne, Dih.mk.injEq, Fin.mk.injEq, true_and]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt ha]
  inv_mul_cancel := by
    intro ⟨fa, ⟨a, ha⟩⟩
    cases fa <;> simp only [dihMul, dihOne, dihInv, Bool.false_eq_true, ↓reduceIte,
      Dih.mk.injEq, Fin.mk.injEq, true_and]
    · exact mod_sub_mod_cancel ha
    · exact mod_sub_add_cancel ha
  mul_inv_cancel := by
    intro ⟨fa, ⟨a, ha⟩⟩
    cases fa <;> simp only [dihMul, dihOne, dihInv, Bool.false_eq_true, ↓reduceIte,
      Dih.mk.injEq, Fin.mk.injEq, true_and]
    · rw [Nat.add_mod_mod]
      exact mod_sub_add_cancel ha
    · exact mod_sub_add_cancel ha

public theorem dih_flip_mul {n : Nat} (hn : 0 < n) (a b : Dih n) :
    (dihMul hn a b).flip = xor a.flip b.flip := by
  cases a with | mk fa _ =>
  cases b with | mk fb _ =>
  cases fa <;> cases fb <;> rfl

public theorem dih_flip_inv {n : Nat} (hn : 0 < n) (a : Dih n) :
    (dihInv hn a).flip = a.flip := by
  cases h : a.flip <;> simp [dihInv, h]

public theorem dih_inDerived_flip_false {n : Nat} (hn : 0 < n) :
    ∀ x : Dih n, @InDerived (Dih n) (dihGrp hn) x → x.flip = false := by
  letI := dihGrp hn
  intro x hx
  induction hx with
  | one => rfl
  | comm a b =>
    change (dihMul hn (dihMul hn (dihMul hn (dihInv hn a) (dihInv hn b)) a) b).flip = false
    rw [dih_flip_mul, dih_flip_mul, dih_flip_mul, dih_flip_inv, dih_flip_inv]
    cases a.flip <;> cases b.flip <;> rfl
  | mul _ _ iha ihb =>
    change (dihMul hn _ _).flip = false
    rw [dih_flip_mul, iha, ihb]; rfl
  | inv _ iha =>
    change (dihInv hn _).flip = false
    rw [dih_flip_inv, iha]

/-- Every dihedral group `D_n` (`n ≥ 1`) is metabelian (`D_n'' = 1`). -/
public theorem dih_metabelian (n : Nat) (hn : 0 < n) :
    @IsMetabelian (Dih n) (dihGrp hn) := by
  letI := dihGrp hn
  intro u v hu hv
  have huf := dih_inDerived_flip_false hn u hu
  have hvf := dih_inDerived_flip_false hn v hv
  cases u with | mk fu ru =>
  cases v with | mk fv rv =>
  simp only at huf hvf
  subst huf; subst hvf
  change dihMul hn ⟨false, ru⟩ ⟨false, rv⟩ = dihMul hn ⟨false, rv⟩ ⟨false, ru⟩
  simp only [dihMul, Dih.mk.injEq, Fin.mk.injEq, true_and]
  rw [Nat.add_comm]

/-- Consequently, every dihedral group `D_n` (`n ≥ 1`) is central-by-metabelian (`[D_n'', D_n] = 1`). -/
public theorem dih_central_by_metabelian (n : Nat) (hn : 0 < n) :
    @IsCentralByMetabelian (Dih n) (dihGrp hn) :=
  @isCentralByMetabelian_of_metabelian (Dih n) (dihGrp hn) (dih_metabelian n hn)

/-! ### Exact Closed-Form Centralizer-Square Counting Formula for `D_n` (`n ≥ 1`) -/

/-- Exact centralizer size `|C_{D_n}(g)|` for `g ∈ D_n`. -/
public def dihCentralizerSize (n : Nat) (g : Dih n) : Nat :=
  if g.flip then
    if n % 2 = 0 then 4 else 2
  else
    if g.rot.val = 0 ∨ (n % 2 = 0 ∧ 2 * g.rot.val = n) then 2 * n else n

/-- All `2n` elements of `D_n` as a duplicate-free list. -/
public def dihAll {n : Nat} (_hn : 0 < n) : List (Dih n) :=
  (List.finRange n).map (fun r => ⟨false, r⟩) ++
  (List.finRange n).map (fun r => ⟨true, r⟩)

/-- Exact count of commuting pairs `(x, g)` for fixed `g ∈ D_n`. -/
public def dihCommCount {n : Nat} (hn : 0 < n) (g : Dih n) : Nat :=
  ((dihAll hn).filter (fun x => decide (dihMul hn x g = dihMul hn g x))).length

/-- Exact count of `H#H` colorings over `Conj(D_n)`: `∑_{g ∈ D_n} |C(g)|^2`. -/
public def dihHHCount {n : Nat} (hn : 0 < n) : Nat :=
  (dihAll hn).foldl (fun acc g => acc + dihCommCount hn g * dihCommCount hn g) 0

/-- Exact closed-form formula: `n³ + 3n² + 4n` (odd `n`) and `n³ + 6n² + 16n` (even `n`). -/
public def dihHHFormula (n : Nat) : Nat :=
  if n % 2 = 0 then n * n * n + 6 * n * n + 16 * n
  else n * n * n + 3 * n * n + 4 * n

private theorem finRange_countP_eq {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (List.finRange n).countP p := by
  rw [List.countP_eq_length_filter]

private theorem countP_finRange_const_true (n : Nat) :
    (List.finRange n).countP (fun _ => true) = n := by
  have h : ∀ (l : List (Fin n)), l.countP (fun _ => true) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ xs ih => simp [ih]
  rw [h, List.length_finRange]

private theorem countP_range_zero_of_le (k : Nat) :
    ∀ m : Nat, m ≤ k → (List.range m).countP (fun r => decide (r = k)) = 0
  | 0, _ => rfl
  | m + 1, hm => by
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    have hne : m ≠ k := Nat.ne_of_lt hm
    rw [countP_range_zero_of_le k m (Nat.le_of_lt hm), decide_eq_false hne]
    rfl

private theorem countP_range_eq_val (n k : Nat) (hk : k < n) :
    (List.range n).countP (fun r => decide (r = k)) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hkm : k = m
    · subst hkm
      rw [countP_range_zero_of_le k k (Nat.le_refl k)]
      simp
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have hne : m ≠ k := fun e => hkm e.symm
      rw [ih hlt]
      simp [hne]

private theorem map_val_finRange (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem countP_finRange_eq_val {n : Nat} (k : Fin n) :
    (List.finRange n).countP (fun r : Fin n => decide (r.val = k.val)) = 1 := by
  have hcp : (List.finRange n).countP (fun r : Fin n => decide (r.val = k.val)) =
      ((List.finRange n).map Fin.val).countP (fun r : Nat => decide (r = k.val)) := by
    rw [List.countP_map]; rfl
  rw [hcp, map_val_finRange n]
  exact countP_range_eq_val n k.val k.isLt

private theorem dih_rot_comm_rot {n : Nat} (hn : 0 < n) (a b : Fin n) :
    dihMul hn ⟨false, a⟩ ⟨false, b⟩ = dihMul hn ⟨false, b⟩ ⟨false, a⟩ := by
  simp only [dihMul, Dih.mk.injEq, Fin.mk.injEq, true_and]
  rw [Nat.add_comm]

private theorem dih_rot_comm_ref_iff {n : Nat} (hn : 0 < n) (a b : Fin n) :
    dihMul hn ⟨false, a⟩ ⟨true, b⟩ = dihMul hn ⟨true, b⟩ ⟨false, a⟩ ↔
      a.val = 0 ∨ (n % 2 = 0 ∧ 2 * a.val = n) := by
  simp only [dihMul, Dih.mk.injEq, Fin.mk.injEq, true_and]
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_eq_of_lt ha]
  constructor
  · intro h
    by_cases hz : a.val = 0
    · exact Or.inl hz
    · right
      have h1 : (b.val + (n - a.val)) % n = (b.val + a.val) % n := h
      have hstep : (b.val + 2 * a.val) % n = b.val := by
        have hs : ((b.val + a.val) + a.val) % n = ((b.val + (n - a.val)) + a.val) % n := by
          rw [← Nat.mod_add_mod, ← h1, Nat.mod_add_mod]
        have hl : (b.val + (n - a.val)) + a.val = b.val + n := by omega
        have hr : (b.val + a.val) + a.val = b.val + 2 * a.val := by omega
        rw [hl, hr, Nat.add_mod_right, Nat.mod_eq_of_lt hb] at hs
        exact hs
      have h2eq : 2 * a.val = n := by
        by_cases h2lt : 2 * a.val < n
        · by_cases hsum : b.val + 2 * a.val < n
          · rw [Nat.mod_eq_of_lt hsum] at hstep; omega
          · have hsub : b.val + 2 * a.val = (b.val + 2 * a.val - n) + n := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep; omega
        · by_cases h2e : 2 * a.val = n
          · exact h2e
          · have hrem : (b.val + 2 * a.val) % n = (b.val + (2 * a.val - n)) % n := by
              have : b.val + 2 * a.val = b.val + (2 * a.val - n) + n := by omega
              rw [this, Nat.add_mod_right]
            rw [hrem] at hstep
            by_cases hsum : b.val + (2 * a.val - n) < n
            · rw [Nat.mod_eq_of_lt hsum] at hstep; omega
            · have hsub : b.val + (2 * a.val - n) = (b.val + (2 * a.val - n) - n) + n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep; omega
      exact ⟨by omega, h2eq⟩
  · intro h
    rcases h with hz | ⟨_, h2⟩
    · rw [hz, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
    · have hna : n - a.val = a.val := by omega
      rw [hna]

private theorem dih_ref_comm_ref_iff {n : Nat} (hn : 0 < n) (a b : Fin n) :
    dihMul hn ⟨true, a⟩ ⟨true, b⟩ = dihMul hn ⟨true, b⟩ ⟨true, a⟩ ↔
      a.val = b.val ∨ (n % 2 = 0 ∧ (a.val + n / 2) % n = b.val) := by
  simp only [dihMul, Dih.mk.injEq, Fin.mk.injEq, true_and]
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor
  · intro h
    by_cases hab : a.val = b.val
    · exact Or.inl hab
    · right
      by_cases hlt : a.val < b.val
      · have h1 : (b.val + (n - a.val)) % n = b.val - a.val := by
          have : b.val + (n - a.val) = (b.val - a.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a.val + (n - b.val)) % n = n - (b.val - a.val) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1, h2] at h
        have hdiff : 2 * (b.val - a.val) = n := by omega
        exact ⟨by omega, by
          have : a.val + n / 2 = b.val := by omega
          rw [this, Nat.mod_eq_of_lt hb]⟩
      · have hgt : b.val < a.val := by omega
        have h1 : (a.val + (n - b.val)) % n = a.val - b.val := by
          have : a.val + (n - b.val) = (a.val - b.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.val + (n - a.val)) % n = n - (a.val - b.val) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1, h2] at h
        have hdiff : 2 * (a.val - b.val) = n := by omega
        exact ⟨by omega, by
          have : a.val + n / 2 = b.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]⟩
  · intro h
    rcases h with hab | ⟨heven, hhalf⟩
    · rw [hab]
    · by_cases hlt : a.val < n / 2
      · have hbval : b.val = a.val + n / 2 := by
          rw [← hhalf, Nat.mod_eq_of_lt (by omega)]
        have h1 : b.val + (n - a.val) = n / 2 + n := by omega
        have h2 : a.val + (n - b.val) = n / 2 := by omega
        rw [h1, h2, Nat.add_mod_right]
      · have hbval : b.val + n / 2 = a.val := by
          have hsum : a.val + n / 2 = (a.val - n / 2) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hhalf
          omega
        have h1 : b.val + (n - a.val) = n / 2 := by omega
        have h2 : a.val + (n - b.val) = n / 2 + n := by omega
        rw [h1, h2, Nat.add_mod_right]

private theorem countP_finRange_two_vals {n : Nat} (k1 k2 : Fin n) (hne : k1.val ≠ k2.val) :
    (List.finRange n).countP (fun r : Fin n => decide (r.val = k1.val ∨ r.val = k2.val)) = 2 := by
  have hsplit : ∀ (l : List (Fin n)),
      l.countP (fun r => decide (r.val = k1.val ∨ r.val = k2.val)) =
      l.countP (fun r => decide (r.val = k1.val)) + l.countP (fun r => decide (r.val = k2.val)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
      by_cases h1 : x.val = k1.val
      · have h2 : x.val ≠ k2.val := fun e => hne (h1 ▸ e)
        have hd12 : decide (x.val = k1.val ∨ x.val = k2.val) = true := decide_eq_true (Or.inl h1)
        have hd1 : decide (x.val = k1.val) = true := decide_eq_true h1
        have hd2 : decide (x.val = k2.val) = false := decide_eq_false h2
        rw [hd12, hd1, hd2]; simp; omega
      · by_cases h2 : x.val = k2.val
        · have hd12 : decide (x.val = k1.val ∨ x.val = k2.val) = true := decide_eq_true (Or.inr h2)
          have hd1 : decide (x.val = k1.val) = false := decide_eq_false h1
          have hd2 : decide (x.val = k2.val) = true := decide_eq_true h2
          rw [hd12, hd1, hd2]; simp; omega
        · have hd12 : decide (x.val = k1.val ∨ x.val = k2.val) = false :=
            decide_eq_false (fun h => h.elim h1 h2)
          have hd1 : decide (x.val = k1.val) = false := decide_eq_false h1
          have hd2 : decide (x.val = k2.val) = false := decide_eq_false h2
          rw [hd12, hd1, hd2]; simp
  rw [hsplit, countP_finRange_eq_val k1, countP_finRange_eq_val k2]

public theorem dih_commCount_eq_centralizerSize {n : Nat} (hn : 0 < n) (g : Dih n) :
    dihCommCount hn g = dihCentralizerSize n g := by
  unfold dihCommCount dihAll dihCentralizerSize
  rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map, finRange_countP_eq, finRange_countP_eq]
  simp only [Function.comp_def]
  cases g with | mk fg rg =>
  cases fg
  · -- g is a rotation ⟨false, rg⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrot : (List.finRange n).countP
        (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨false, rg⟩ = dihMul hn ⟨false, rg⟩ ⟨false, r⟩)) = n := by
      have : (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨false, rg⟩ = dihMul hn ⟨false, rg⟩ ⟨false, r⟩)) =
          (fun _ => true) := by
        funext r; exact decide_eq_true (dih_rot_comm_rot hn r rg)
      rw [this, countP_finRange_const_true]
    rw [hrot]
    by_cases hcent : rg.val = 0 ∨ (n % 2 = 0 ∧ 2 * rg.val = n)
    · simp only [hcent, ↓reduceIte]
      have href : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨false, rg⟩ = dihMul hn ⟨false, rg⟩ ⟨true, r⟩)) = n := by
        have : (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨false, rg⟩ = dihMul hn ⟨false, rg⟩ ⟨true, r⟩)) =
            (fun _ => true) := by
          funext r
          exact decide_eq_true ((dih_rot_comm_ref_iff hn rg r).mpr hcent).symm
        rw [this, countP_finRange_const_true]
      rw [href]; omega
    · simp only [hcent, ↓reduceIte]
      have href : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨false, rg⟩ = dihMul hn ⟨false, rg⟩ ⟨true, r⟩)) = 0 := by
        have hzero : ∀ (l : List (Fin n)) (p : Fin n → Bool),
            (∀ x, p x = false) → l.countP p = 0 := by
          intro l p hp
          induction l with
          | nil => rfl
          | cons x xs ih => rw [List.countP_cons, hp x]; exact ih
        apply hzero
        intro r
        exact decide_eq_false (fun h => hcent ((dih_rot_comm_ref_iff hn rg r).mp h.symm))
      rw [href]; omega
  · -- g is a reflection ⟨true, rg⟩
    simp only [↓reduceIte]
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hhalf_lt : n / 2 < n := by omega
      let k0 : Fin n := ⟨0, hn⟩
      let kh : Fin n := ⟨n / 2, hhalf_lt⟩
      have hrot : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩)) = 2 := by
        have heq : (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩)) =
            (fun r : Fin n => decide (r.val = k0.val ∨ r.val = kh.val)) := by
          funext r
          by_cases h : dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩
          · have h' := (dih_rot_comm_ref_iff hn r rg).mp h
            have hor : r.val = k0.val ∨ r.val = kh.val := by
              rcases h' with h0 | ⟨_, h2⟩
              · exact Or.inl h0
              · exact Or.inr (by dsimp [kh]; omega)
            simp [h, hor]
          · have hnot : ¬ (r.val = k0.val ∨ r.val = kh.val) := by
              intro hor
              apply h; apply (dih_rot_comm_ref_iff hn r rg).mpr
              rcases hor with h0 | hh
              · exact Or.inl h0
              · exact Or.inr ⟨heven, by dsimp [kh] at hh; omega⟩
            simp [h, hnot]
        rw [heq]
        exact countP_finRange_two_vals k0 kh (by dsimp [k0, kh]; omega)
      let rg2 : Fin n := ⟨(rg.val + n / 2) % n, Nat.mod_lt _ hn⟩
      have href : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩)) = 2 := by
        have heq : (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩)) =
            (fun r : Fin n => decide (r.val = rg.val ∨ r.val = rg2.val)) := by
          funext r
          by_cases h : dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩
          · have h' := (dih_ref_comm_ref_iff hn r rg).mp h
            have hor : r.val = rg.val ∨ r.val = rg2.val := by
              rcases h' with heq' | ⟨_, hs⟩
              · exact Or.inl heq'
              · right
                dsimp [rg2]
                have hrg := rg.isLt; have hr := r.isLt
                have : (r.val + n / 2 + n / 2) % n = (rg.val + n / 2) % n := by
                  rw [← Nat.mod_add_mod, hs]
                have hadd : r.val + n / 2 + n / 2 = r.val + n := by omega
                rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at this
                exact this
            simp [h, hor]
          · have hnot : ¬ (r.val = rg.val ∨ r.val = rg2.val) := by
              intro hor
              apply h; apply (dih_ref_comm_ref_iff hn r rg).mpr
              rcases hor with heq' | h2
              · exact Or.inl heq'
              · right; refine ⟨heven, ?_⟩
                dsimp [rg2] at h2
                have hrg := rg.isLt
                rw [h2, Nat.mod_add_mod]
                have : rg.val + n / 2 + n / 2 = rg.val + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrg]
            simp [h, hnot]
        rw [heq]
        apply countP_finRange_two_vals rg rg2
        dsimp [rg2]; have hrg := rg.isLt
        by_cases hlt : rg.val < n / 2
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hsub : rg.val + n / 2 = (rg.val + n / 2 - n) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hrot, href]
    · simp only [heven, ↓reduceIte]
      let k0 : Fin n := ⟨0, hn⟩
      have hrot : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩)) = 1 := by
        have heq : (fun r : Fin n => decide (dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩)) =
            (fun r : Fin n => decide (r.val = k0.val)) := by
          funext r
          by_cases h : dihMul hn ⟨false, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨false, r⟩
          · have h' := (dih_rot_comm_ref_iff hn r rg).mp h
            rcases h' with h0 | ⟨he, _⟩
            · simp [h, k0, h0]
            · exact absurd he heven
          · have h0 : r.val ≠ k0.val := fun e => h ((dih_rot_comm_ref_iff hn r rg).mpr (Or.inl e))
            simp [h, h0]
        rw [heq]; exact countP_finRange_eq_val k0
      have href : (List.finRange n).countP
          (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩)) = 1 := by
        have heq : (fun r : Fin n => decide (dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩)) =
            (fun r : Fin n => decide (r.val = rg.val)) := by
          funext r
          by_cases h : dihMul hn ⟨true, r⟩ ⟨true, rg⟩ = dihMul hn ⟨true, rg⟩ ⟨true, r⟩
          · have h' := (dih_ref_comm_ref_iff hn r rg).mp h
            rcases h' with h0 | ⟨he, _⟩
            · simp [h, h0]
            · exact absurd he heven
          · have h0 : r.val ≠ rg.val := fun e => h ((dih_ref_comm_ref_iff hn r rg).mpr (Or.inl e))
            simp [h, h0]
        rw [heq]; exact countP_finRange_eq_val rg
      rw [hrot, href]

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_add_const {α : Type} (l : List α) (c : Nat) :
    l.foldl (fun acc _ => acc + c) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_shift, ih, Nat.succ_mul, Nat.add_comm]

private theorem foldl_add_if {α : Type} (l : List α) (p : α → Bool) (a b : Nat) :
    l.foldl (fun acc x => acc + if p x then a else b) 0 =
      l.countP p * a + (l.length - l.countP p) * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons, List.countP_cons]
    rw [foldl_add_shift, ih]
    have hle : xs.countP p ≤ xs.length := List.countP_le_length
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsub : xs.length + 1 - xs.countP p = (xs.length - xs.countP p) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    · simp only [↓reduceIte]
      have hsub : xs.length + 1 - (xs.countP p + 1) = xs.length - xs.countP p := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

/-- **Exact Closed-Form Dihedral `H#H` Theorem (All `n ≥ 1`):**
    `∑_{g ∈ D_n} |C_{D_n}(g)|² = n³ + 3n² + 4n` (odd `n`) and `n³ + 6n² + 16n` (even `n`). -/
public theorem dih_hh_exact_formula (n : Nat) (hn : 0 < n) :
    dihHHCount hn = dihHHFormula n := by
  unfold dihHHCount dihAll dihHHFormula
  have hrew : ∀ (l : List (Dih n)) (init : Nat),
      l.foldl (fun acc g => acc + dihCommCount hn g * dihCommCount hn g) init =
      l.foldl (fun acc g => acc + dihCentralizerSize n g * dihCentralizerSize n g) init := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, dih_commCount_eq_centralizerSize hn x]
      exact ih _
  rw [hrew, List.foldl_append, foldl_add_shift, List.foldl_map, List.foldl_map]
  by_cases heven : n % 2 = 0
  · simp only [heven, ↓reduceIte]
    -- Reflections: each has centralizer size 4, so 4*4 = 16
    have href : (List.finRange n).foldl
        (fun acc r => acc + dihCentralizerSize n ⟨true, r⟩ * dihCentralizerSize n ⟨true, r⟩) 0 =
        n * 16 := by
      have : (List.finRange n).foldl
          (fun acc r => acc + dihCentralizerSize n ⟨true, r⟩ * dihCentralizerSize n ⟨true, r⟩) 0 =
          (List.finRange n).foldl (fun acc _ => acc + 16) 0 := by
        congr 1; funext acc r; simp [dihCentralizerSize, heven]
      rw [this, foldl_add_const, List.length_finRange]
    -- Rotations: 2 central elements (0 and n/2) give (2n)^2, remaining n-2 give n^2
    let k0 : Fin n := ⟨0, hn⟩
    let kh : Fin n := ⟨n / 2, by omega⟩
    have hrot : (List.finRange n).foldl
        (fun acc r => acc + dihCentralizerSize n ⟨false, r⟩ * dihCentralizerSize n ⟨false, r⟩) 0 =
        2 * (2 * n * (2 * n)) + (n - 2) * (n * n) := by
      have hfn : (List.finRange n).foldl
          (fun acc r => acc + dihCentralizerSize n ⟨false, r⟩ * dihCentralizerSize n ⟨false, r⟩) 0 =
          (List.finRange n).foldl
            (fun acc r => acc + if decide (r.val = k0.val ∨ r.val = kh.val)
                                then (2 * n * (2 * n)) else (n * n)) 0 := by
        congr 1; funext acc r
        simp only [dihCentralizerSize, Bool.false_eq_true, ↓reduceIte, heven, true_and]
        by_cases h : r.val = 0 ∨ 2 * r.val = n
        · have hor : r.val = k0.val ∨ r.val = kh.val := by
            rcases h with h0 | h2
            · exact Or.inl h0
            · exact Or.inr (by dsimp [kh]; omega)
          simp [h, hor]
        · have hnot : ¬ (r.val = k0.val ∨ r.val = kh.val) := by
            intro hor; apply h
            rcases hor with h0 | hh
            · exact Or.inl h0
            · exact Or.inr (by dsimp [kh] at hh; omega)
          simp [h, hnot]
      rw [hfn, foldl_add_if, countP_finRange_two_vals k0 kh (by dsimp [k0, kh]; omega), List.length_finRange]
    rw [hrot, href]
    have hge2 : 2 ≤ n := by omega
    have hlin : (n - 2) * (n * n) + 2 * (n * n) = n * (n * n) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : 2 * (2 * n * (2 * n)) = 8 * (n * n) := by
      have hsq : 2 * n * (2 * n) = 4 * (n * n) := by
        calc 2 * n * (2 * n) = 2 * (n * (2 * n)) := Nat.mul_assoc 2 n (2 * n)
          _ = 2 * (2 * (n * n)) := by rw [Nat.mul_left_comm n 2 n]
          _ = 4 * (n * n) := by rw [← Nat.mul_assoc]
      rw [hsq, ← Nat.mul_assoc]
    rw [h2]
    have hmul1 : n * n * n = n * (n * n) := Nat.mul_assoc n n n
    have hmul6 : 6 * n * n = 6 * (n * n) := Nat.mul_assoc 6 n n
    rw [hmul1, hmul6]
    omega
  · simp only [heven, ↓reduceIte]
    -- Reflections: each has centralizer size 2, so 2*2 = 4
    have href : (List.finRange n).foldl
        (fun acc r => acc + dihCentralizerSize n ⟨true, r⟩ * dihCentralizerSize n ⟨true, r⟩) 0 =
        n * 4 := by
      have : (List.finRange n).foldl
          (fun acc r => acc + dihCentralizerSize n ⟨true, r⟩ * dihCentralizerSize n ⟨true, r⟩) 0 =
          (List.finRange n).foldl (fun acc _ => acc + 4) 0 := by
        congr 1; funext acc r; simp [dihCentralizerSize, heven]
      rw [this, foldl_add_const, List.length_finRange]
    -- Rotations: 1 central element (0) gives (2n)^2, remaining n-1 give n^2
    let k0 : Fin n := ⟨0, hn⟩
    have hrot : (List.finRange n).foldl
        (fun acc r => acc + dihCentralizerSize n ⟨false, r⟩ * dihCentralizerSize n ⟨false, r⟩) 0 =
        1 * (2 * n * (2 * n)) + (n - 1) * (n * n) := by
      have hfn : (List.finRange n).foldl
          (fun acc r => acc + dihCentralizerSize n ⟨false, r⟩ * dihCentralizerSize n ⟨false, r⟩) 0 =
          (List.finRange n).foldl
            (fun acc r => acc + if decide (r.val = k0.val)
                                then (2 * n * (2 * n)) else (n * n)) 0 := by
        congr 1; funext acc r
        simp only [dihCentralizerSize, Bool.false_eq_true, ↓reduceIte, heven, false_and, or_false]
        by_cases h0 : r.val = 0
        · simp [k0, h0]
        · simp [k0, h0]
      rw [hfn, foldl_add_if, countP_finRange_eq_val k0, List.length_finRange]
    rw [hrot, href]
    have hlin : (n - 1) * (n * n) + 1 * (n * n) = n * (n * n) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h4 : 1 * (2 * n * (2 * n)) = 4 * (n * n) := by
      rw [Nat.one_mul]
      calc 2 * n * (2 * n) = 2 * (n * (2 * n)) := Nat.mul_assoc 2 n (2 * n)
        _ = 2 * (2 * (n * n)) := by rw [Nat.mul_left_comm n 2 n]
        _ = 4 * (n * n) := by rw [← Nat.mul_assoc]
    rw [h4]
    have hmul1 : n * n * n = n * (n * n) := Nat.mul_assoc n n n
    have hmul3 : 3 * n * n = 3 * (n * n) := Nat.mul_assoc 3 n n
    rw [hmul1, hmul3]
    omega

/-- Concrete refutations of Fan (arXiv:2509.03544) reported `H#H` counts for `D_3..D_7`. -/
public theorem dih_hh_d3 : dihHHCount (n := 3) (by decide) = 66 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d4 : dihHHCount (n := 4) (by decide) = 224 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d5 : dihHHCount (n := 5) (by decide) = 220 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d6 : dihHHCount (n := 6) (by decide) = 528 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d7 : dihHHCount (n := 7) (by decide) = 518 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d8 : dihHHCount (n := 8) (by decide) = 1024 := by
  rw [dih_hh_exact_formula]; rfl
public theorem dih_hh_d9 : dihHHCount (n := 9) (by decide) = 1008 := by
  rw [dih_hh_exact_formula]; rfl

public theorem fan_d5_160_refuted : dihHHCount (n := 5) (by decide) ≠ 160 := by
  rw [dih_hh_d5]; decide

end LtsCausality.GroupCore
