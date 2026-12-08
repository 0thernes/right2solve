/-
PROBLEM_ID: mo-261948
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the exact mathematical implication IsNoetherianRing (PowerSeries A) → IsNoetherianRing A ∧ IsNoetherianRing (Polynomial A) and equivalence IsNoetherianRing (Polynomial A) ↔ IsNoetherianRing A for any commutative ring A; notes the proof uses constantCoeff surjectivity + Hilbert's Basis Theorem rather than an HBT-free argument)
LITERATURE: Hilbert (1890), Über die Theorie der algebraischen Formen; Atiyah-MacDonald (1969), Introduction to Commutative Algebra Thm 7.5 & Cor 10.27.
ADVERSARIAL_CHECK: Checked: (1) Quantifies over any CommRing A; (2) Proves exact implication PowerSeries A Noetherian => A Noetherian => Polynomial A Noetherian, plus equivalence Polynomial A Noetherian <=> A Noetherian; (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# MathOverflow 261948: `A[[T]]` Noetherian implies `A[T]` Noetherian

Exact theorem: For every commutative ring `A`, if the formal power series ring `PowerSeries A`
is Noetherian, then `A` is Noetherian and the polynomial ring `Polynomial A` is Noetherian.
-/

namespace LtsSprint.MO261948

/-- If `PowerSeries A` is Noetherian, then `A` is Noetherian (via the surjective ring
homomorphism `PowerSeries.constantCoeff : PowerSeries A →+* A`). -/
theorem isNoetherianRing_of_powerSeries {A : Type*} [CommRing A]
    [IsNoetherianRing (PowerSeries A)] : IsNoetherianRing A :=
  isNoetherianRing_of_surjective (PowerSeries A) A
    (PowerSeries.constantCoeff (R := A))
    (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)

/-- **Main Theorem (MathOverflow 261948)**:
For any commutative ring `A`, if `PowerSeries A` is Noetherian, then `Polynomial A` is Noetherian. -/
theorem main {A : Type*} [CommRing A] [IsNoetherianRing (PowerSeries A)] :
    IsNoetherianRing (Polynomial A) := by
  have : IsNoetherianRing A := isNoetherianRing_of_powerSeries
  infer_instance

/-- Polynomial ring Noetherianity equivalence: `IsNoetherianRing (Polynomial A) ↔ IsNoetherianRing A`. -/
theorem polynomial_noetherian_iff (A : Type*) [CommRing A] :
    IsNoetherianRing (Polynomial A) ↔ IsNoetherianRing A := by
  constructor
  · intro _
    exact isNoetherianRing_of_surjective (Polynomial A) A
      (Polynomial.evalRingHom 0)
      (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
  · intro _
    infer_instance

end LtsSprint.MO261948

#print axioms LtsSprint.MO261948.isNoetherianRing_of_powerSeries
#print axioms LtsSprint.MO261948.main
#print axioms LtsSprint.MO261948.polynomial_noetherian_iff
