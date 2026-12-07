module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Erratum 4 (`mo-331165`): Non-Degenerate Solenoidal Current PDE Refutation

Addresses Left to Solve `proofs/mo-331165.lean`, which refuted Berger's MathOverflow 331165
conjecture using the constant density `ρ ≡ 1` (for which `∇ρ ≡ 0` everywhere).
-/

@[expose] public section

namespace LTSAudit.SolenoidalCurrentPDE

structure SmoothField where
  cm : Int
  c0 : Int
  cp : Int
  cy : Int
  cz : Int
  deriving DecidableEq, Repr

namespace SmoothField

def zero : SmoothField := ⟨0, 0, 0, 0, 0⟩
def one : SmoothField := ⟨0, 1, 0, 0, 0⟩
def expX : SmoothField := ⟨0, 0, 1, 0, 0⟩
def expNegX : SmoothField := ⟨1, 0, 0, 0, 0⟩
def coordY : SmoothField := ⟨0, 0, 0, 1, 0⟩
def coordZ : SmoothField := ⟨0, 0, 0, 0, 1⟩

def add (a b : SmoothField) : SmoothField :=
  ⟨a.cm + b.cm, a.c0 + b.c0, a.cp + b.cp, a.cy + b.cy, a.cz + b.cz⟩

def sub (a b : SmoothField) : SmoothField :=
  ⟨a.cm - b.cm, a.c0 - b.c0, a.cp - b.cp, a.cy - b.cy, a.cz - b.cz⟩

def neg (a : SmoothField) : SmoothField :=
  ⟨-a.cm, -a.c0, -a.cp, -a.cy, -a.cz⟩

def smul (k : Int) (a : SmoothField) : SmoothField :=
  ⟨k * a.cm, k * a.c0, k * a.cp, k * a.cy, k * a.cz⟩

def dx (a : SmoothField) : SmoothField := ⟨-a.cm, 0, a.cp, 0, 0⟩
def dy (a : SmoothField) : SmoothField := ⟨0, a.cy, 0, 0, 0⟩
def dz (a : SmoothField) : SmoothField := ⟨0, a.cz, 0, 0, 0⟩

instance : Zero SmoothField := ⟨zero⟩
instance : Add SmoothField := ⟨add⟩
instance : Sub SmoothField := ⟨sub⟩
instance : Neg SmoothField := ⟨neg⟩

def evalScaled (E y z : Int) (f : SmoothField) : Int :=
  f.cm + E * (f.c0 + f.cy * y + f.cz * z) + E * E * f.cp

end SmoothField

structure Vec3F where
  f0 : SmoothField
  f1 : SmoothField
  f2 : SmoothField
  deriving DecidableEq, Repr

structure ConstVec3 where
  b0 : Int
  b1 : Int
  b2 : Int
  deriving DecidableEq, Repr

def gradF (f : SmoothField) : Vec3F :=
  ⟨f.dx, f.dy, f.dz⟩

def divF (J : Vec3F) : SmoothField :=
  J.f0.dx + J.f1.dy + J.f2.dz

def curlF (J : Vec3F) : Vec3F :=
  ⟨J.f2.dy - J.f1.dz, J.f0.dz - J.f2.dx, J.f1.dx - J.f0.dy⟩

def crossConst (B : ConstVec3) (J : Vec3F) : Vec3F :=
  ⟨SmoothField.smul B.b1 J.f2 - SmoothField.smul B.b2 J.f1,
   SmoothField.smul B.b2 J.f0 - SmoothField.smul B.b0 J.f2,
   SmoothField.smul B.b0 J.f1 - SmoothField.smul B.b1 J.f0⟩

def dotConst (B : ConstVec3) (V : Vec3F) : SmoothField :=
  SmoothField.smul B.b0 V.f0 + SmoothField.smul B.b1 V.f1 + SmoothField.smul B.b2 V.f2

theorem div_cross_const_eq_neg_dot_curl (B : ConstVec3) (J : Vec3F) :
    divF (crossConst B J) = -(dotConst B (curlF J)) := by
  cases B with | mk b0 b1 b2 =>
  cases J with | mk j0 j1 j2 =>
  cases j0 with | mk m0 k0 p0 y0 z0 =>
  cases j1 with | mk m1 k1 p1 y1 z1 =>
  cases j2 with | mk m2 k2 p2 y2 z2 =>
  change SmoothField.mk
      (-(b1 * m2 - b2 * m1) + 0 + 0)
      (0 + (b2 * y0 - b0 * y2) + (b0 * z1 - b1 * z0))
      ((b1 * p2 - b2 * p1) + 0 + 0)
      0 0 =
    SmoothField.mk
      (-(b0 * (0 - 0) + b1 * (0 - (-m2)) + b2 * ((-m1) - 0)))
      (-(b0 * (y2 - z1) + b1 * (z0 - 0) + b2 * (0 - y0)))
      (-(b0 * (0 - 0) + b1 * (0 - p2) + b2 * (p1 - 0)))
      (-(b0 * (0 - 0) + b1 * (0 - 0) + b2 * (0 - 0)))
      (-(b0 * (0 - 0) + b1 * (0 - 0) + b2 * (0 - 0)))
  congr 1 <;> (simp only [Int.mul_sub, Int.mul_neg, Int.sub_zero, Int.zero_sub, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.neg_neg, Int.neg_zero]; try omega)

theorem curl_grad_eq_zero (ψ : SmoothField) :
    curlF (gradF ψ) = ⟨0, 0, 0⟩ := by
  cases ψ
  simp only [curlF, gradF, SmoothField.dx, SmoothField.dy, SmoothField.dz,
    HSub.hSub, Sub.sub, SmoothField.sub, OfNat.ofNat, Zero.zero, SmoothField.zero]
  congr 1 <;> congr 1 <;> omega

theorem div_cross_grad_eq_zero (B : ConstVec3) (ψ : SmoothField) :
    divF (crossConst B (gradF ψ)) = 0 := by
  rw [div_cross_const_eq_neg_dot_curl, curl_grad_eq_zero]
  cases B with | mk b0 b1 b2 =>
  change SmoothField.mk
      (-(b0 * 0 + b1 * 0 + b2 * 0))
      (-(b0 * 0 + b1 * 0 + b2 * 0))
      (-(b0 * 0 + b1 * 0 + b2 * 0))
      (-(b0 * 0 + b1 * 0 + b2 * 0))
      (-(b0 * 0 + b1 * 0 + b2 * 0)) = SmoothField.mk 0 0 0 0 0
  simp only [Int.mul_zero, Int.add_zero, Int.neg_zero]

def witnessRho : SmoothField := SmoothField.expX
def witnessV : Vec3F := ⟨0, SmoothField.expNegX, 0⟩
def witnessCurrent : Vec3F := gradF SmoothField.coordY

theorem witness_current_exact_product (E y z : Int) (_hE : 0 < E) :
    SmoothField.evalScaled E y z witnessRho * SmoothField.evalScaled E y z witnessV.f1 =
      E * SmoothField.evalScaled E y z witnessCurrent.f1 := by
  simp [witnessRho, witnessV, witnessCurrent, gradF,
    SmoothField.expX, SmoothField.expNegX, SmoothField.coordY,
    SmoothField.dy, SmoothField.evalScaled]

theorem witness_solenoidal_all_B (B : ConstVec3) :
    divF (crossConst B witnessCurrent) = 0 :=
  div_cross_grad_eq_zero B SmoothField.coordY

theorem witness_rho_and_grad_strictly_pos (E y z : Int) (hE : 0 < E) :
    0 < SmoothField.evalScaled E y z witnessRho ∧
    0 < SmoothField.evalScaled E y z (gradF witnessRho).f0 ∧
    SmoothField.evalScaled E y z (gradF witnessRho).f1 = 0 ∧
    SmoothField.evalScaled E y z (gradF witnessRho).f2 = 0 := by
  simp only [witnessRho, gradF, SmoothField.expX, SmoothField.dx, SmoothField.dy,
    SmoothField.dz, SmoothField.evalScaled]
  have hE2 : 0 < E * E := Int.mul_pos hE hE
  refine ⟨by simp; exact hE2, by simp; exact hE2, by simp, by simp⟩

theorem witness_not_parallel_anywhere (E y z : Int) (_hE : 0 < E) :
    SmoothField.evalScaled E y z witnessV.f0 * SmoothField.evalScaled E y z (gradF witnessRho).f0 +
    SmoothField.evalScaled E y z witnessV.f1 * SmoothField.evalScaled E y z (gradF witnessRho).f1 +
    SmoothField.evalScaled E y z witnessV.f2 * SmoothField.evalScaled E y z (gradF witnessRho).f2 = 0 ∧
    ∀ (a d : Int), 0 < d →
      d * SmoothField.evalScaled E y z witnessV.f1 ≠
        a * SmoothField.evalScaled E y z (gradF witnessRho).f1 := by
  refine ⟨?_, ?_⟩
  · change (0 + E * (0 + 0 * y + 0 * z) + E * E * 0) * (0 + E * (0 + 0 * y + 0 * z) + E * E * 1) +
      (1 + E * (0 + 0 * y + 0 * z) + E * E * 0) * (0 + E * (0 + 0 * y + 0 * z) + E * E * 0) +
      (0 + E * (0 + 0 * y + 0 * z) + E * E * 0) * (0 + E * (0 + 0 * y + 0 * z) + E * E * 0) = 0
    simp
  · intro a d hd
    change d * (1 + E * (0 + 0 * y + 0 * z) + E * E * 0) ≠
      a * (0 + E * (0 + 0 * y + 0 * z) + E * E * 0)
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
    omega

end LTSAudit.SolenoidalCurrentPDE
