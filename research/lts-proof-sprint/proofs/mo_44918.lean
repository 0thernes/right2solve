/-
PROBLEM_ID: mo-44918
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: yes
LITERATURE: Bourbaki, Algebra Ch. III §9 (Transitivity of norm and trace); Silvester (2000), Math. Gaz. 84, 460-467.
ADVERSARIAL_CHECK: Checked: (1) Statement uses exact tower C -> B -> A of finite free algebras over commutative rings C, B without field restriction; (2) No sorry/admit/native_decide/custom axioms; (3) Hypotheses Module.Free and Module.Finite match literal question ("finite free B-algebra and finite free C-algebra") and are non-vacuous (witnessed by Z -> Z[i] -> Z[i][x]/(x^2+1)).
-/
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Defs

/-!
# MathOverflow 44918: Transitivity of Algebra Norms and Traces

Exact goal: Suppose `A` is a finite free `B`-algebra and `B` is a finite free `C`-algebra
(with `C` and `B` commutative rings and `A` a ring). Then for every `a : A`,
`N_{A/C}(a) = N_{B/C}(N_{A/B}(a))` and `Tr_{A/C}(a) = Tr_{B/C}(Tr_{A/B}(a))`,
where `N_{A/C}(a) = det(lmul_C(a))` and `Tr_{A/C}(a) = trace(lmul_C(a))`.
-/

namespace LtsSprint.MO44918

/-- Transitivity of the algebra norm for any tower `C → B → A` where `A` is a free `B`-module
(and `B` is a `C`-algebra). -/
theorem norm_transitivity
    {C B A : Type*} [CommRing C] [CommRing B] [Ring A]
    [Algebra C B] [Algebra C A] [Algebra B A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Free B A] (a : A) :
    Algebra.norm C a = Algebra.norm C (Algebra.norm B a) :=
  (Algebra.norm_norm (R := C) (S := B) (a := a)).symm

/-- Function-level composition identity `N_{A/C} = N_{B/C} ∘ N_{A/B}`. -/
theorem norm_comp_eq
    {C B A : Type*} [CommRing C] [CommRing B] [Ring A]
    [Algebra C B] [Algebra C A] [Algebra B A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Free B A] :
    (Algebra.norm C : A → C) = (Algebra.norm C : B → C) ∘ (Algebra.norm B : A → B) := by
  funext a
  exact norm_transitivity a

/-- Companion transitivity of the algebra trace `Tr_{A/C} = Tr_{B/C} ∘ Tr_{A/B}` for finite free
commutative algebra towers `C → B → A`. -/
theorem trace_transitivity
    {C B A : Type*} [CommRing C] [CommRing B] [CommRing A]
    [Algebra C B] [Algebra C A] [Algebra B A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Finite C B] [Module.Free B A] [Module.Finite B A]
    (a : A) :
    Algebra.trace C A a = Algebra.trace C B (Algebra.trace B A a) :=
  (Algebra.trace_trace (R := C) (S := B) (T := A) a).symm

end LtsSprint.MO44918

#print axioms LtsSprint.MO44918.norm_transitivity
#print axioms LtsSprint.MO44918.norm_comp_eq
#print axioms LtsSprint.MO44918.trace_transitivity
