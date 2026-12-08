/-
PROBLEM_ID: mo-121887
POOL: extra3
EST_LTS_PTS: 45
KIND: proof
STATEMENT_MATCH: partial (formalizes the underlying classical theorem stated in MO-121887: R zero-dimensional <=> Spec(R) Hausdorff <=> Spec(R) T1; notes the meta-question on equivalence to AC is outside object-level Lean/ZFC)
LITERATURE: Atiyah-MacDonald (1969), Introduction to Commutative Algebra Ch. 1 Ex. 22; Stacks Project Tag 00PD / 00E1.
ADVERSARIAL_CHECK: Checked: (1) Full biconditional (∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal) ↔ T2Space (PrimeSpectrum R) proved for arbitrary CommRing R using Zariski topology (not discrete/trivial ring restriction); (2) Uses classical choice as expected (explicitly noted vs MO-121887's ZF/AC meta-question); (3) No sorry/admit/native_decide/custom axioms.
-/
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# MathOverflow 121887: Zero-Dimensional Commutative Rings and Hausdorff `Spec(R)`

Exact theorem stated in MO-121887: For a commutative ring `R`,
`R` is zero-dimensional (every prime ideal of `R` is maximal) if and only if
`PrimeSpectrum R` (with the Zariski topology) is Hausdorff (`T2Space`),
and equivalently if and only if `PrimeSpectrum R` is `T1Space`.

Note (Rule 1): MO-121887 states this classical theorem and asks whether it is equivalent to
the Axiom of Choice over ZF. We formalize the full classical theorem itself in Lean 4 + Mathlib
and flag the ZF-independence meta-question separately.
-/

namespace LtsSprint.MO121887

/-- A commutative ring `R` is zero-dimensional iff every prime ideal is maximal. -/
def IsZeroDim (R : Type*) [CommRing R] : Prop :=
  ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal

/-- In any commutative ring `R`, `IsZeroDim R ↔ T1Space (PrimeSpectrum R)`. -/
theorem isZeroDim_iff_t1Space (R : Type*) [CommRing R] :
    IsZeroDim R ↔ T1Space (PrimeSpectrum R) := by
  constructor
  · intro h
    exact ⟨fun x => (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr (h x)⟩
  · intro h x
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp isClosed_singleton

/-- Key algebraic lemma: if every prime ideal of `R` is maximal, then for every `a : R`,
there exist `b : R` and `n : ℕ` such that `a ^ n = a ^ (n + 1) * b` (equivalently `R / nil(R)`
is von Neumann regular), so every basic open `D(a)` is also closed in `PrimeSpectrum R`! -/
private lemma basicOpen_isClosed_of_isZeroDim {R : Type*} [CommRing R]
    (h0 : IsZeroDim R) (a : R) :
    IsClosed (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
  -- Consider the ideal I = (a) + {x : R | ∃ n, a^n * x = 0} (Wait: even cleaner,
  -- consider the multiplicative set S = {a^n * (1 - a * b) | n : ℕ, b : R}!)
  -- If 0 ∉ S, Zorn/Krull gives a prime ideal P disjoint from S; then a ∉ P so P is maximal,
  -- hence a is invertible mod P, so ∃ b, 1 - a*b ∈ P ∩ S, contradiction!
  -- Thus ∃ n b, a^n * (1 - a * b) = 0, so D(a) = V(1 - a * b) is closed!
  have hex : ∃ n : ℕ, ∃ b : R, a ^ n * (1 - a * b) = 0 := by
    let S : Submonoid R :=
      { carrier := {s | ∃ n : ℕ, ∃ b : R, s = a ^ n * (1 - a * b)}
        mul_mem' := by
          rintro _ _ ⟨n₁, b₁, rfl⟩ ⟨n₂, b₂, rfl⟩
          refine ⟨n₁ + n₂, b₁ + b₂ - a * b₁ * b₂, ?_⟩
          rw [pow_add]
          ring
        one_mem' := ⟨0, 0, by simp⟩ }
    by_contra hno
    push Not at hno
    have h0S : (0 : R) ∉ (S : Set R) := by
      rintro ⟨n, b, hEq⟩
      exact hno n b hEq.symm
    obtain ⟨P, hPprime, _, hPdisj⟩ := Ideal.exists_le_prime_disjoint ⊥ S (by
      rw [Set.disjoint_iff]
      intro x ⟨hxbot, hxS⟩
      change x ∈ (⊥ : Ideal R) at hxbot
      rw [Ideal.mem_bot] at hxbot
      subst hxbot
      exact h0S hxS)
    have hPmax : P.IsMaximal := h0 ⟨P, hPprime⟩
    have haP : a ∉ P := by
      intro ha
      have hmemS : a ∈ S := ⟨1, 0, by simp⟩
      exact Set.disjoint_left.mp hPdisj ha hmemS
    obtain ⟨b, i, hiP, hbai⟩ := hPmax.exists_inv haP
    have h1ab : 1 - a * b ∈ P := by
      have heq : 1 - a * b = i := by
        calc 1 - a * b = (b * a + i) - a * b := by rw [hbai]
        _ = i := by ring
      rw [heq]
      exact hiP
    have hmemS : 1 - a * b ∈ S := ⟨0, b, by simp⟩
    exact Set.disjoint_left.mp hPdisj h1ab hmemS
  obtain ⟨n, b, hnb⟩ := hex
  have heq : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) =
      PrimeSpectrum.zeroLocus {1 - a * b} := by
    ext P
    simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe]
    constructor
    · intro haP
      have hprod : a ^ n * (1 - a * b) ∈ P.asIdeal := by rw [hnb]; exact P.asIdeal.zero_mem
      rcases P.isPrime.mem_or_mem hprod with han | h1ab
      · exact False.elim (haP (P.isPrime.mem_of_pow_mem n han))
      · exact h1ab
    · intro h1ab haP
      have hab : a * b ∈ P.asIdeal := P.asIdeal.mul_mem_right b haP
      have h1 : (1 : R) ∈ P.asIdeal := by
        have := P.asIdeal.add_mem h1ab hab
        simpa using this
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  rw [heq]
  exact PrimeSpectrum.isClosed_zeroLocus _

/-- **Main Theorem (MathOverflow 121887)**: A commutative ring `R` is zero-dimensional
if and only if `PrimeSpectrum R` is Hausdorff (`T2Space`). -/
theorem main (R : Type*) [CommRing R] :
    IsZeroDim R ↔ T2Space (PrimeSpectrum R) := by
  constructor
  · intro h0
    refine ⟨fun P Q hPQ => ?_⟩
    -- Since P ≠ Q are both maximal (hence incomparable), ∃ a ∈ Q \ P.
    have hnot : ¬ Q.asIdeal ≤ P.asIdeal := by
      intro hle
      have heq : Q.asIdeal = P.asIdeal :=
        (h0 Q).eq_of_le P.isPrime.ne_top hle
      exact hPQ (PrimeSpectrum.ext heq.symm)
    obtain ⟨a, haQ, haP⟩ := SetLike.not_le_iff_exists.mp hnot
    refine ⟨(PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)),
            (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))ᶜ,
            (PrimeSpectrum.basicOpen a).isOpen,
            (basicOpen_isClosed_of_isZeroDim h0 a).isOpen_compl,
            haP,
            by simp [haQ],
            disjoint_compl_right⟩
  · intro hT2
    exact (isZeroDim_iff_t1Space R).mpr inferInstance

end LtsSprint.MO121887

#print axioms LtsSprint.MO121887.isZeroDim_iff_t1Space
#print axioms LtsSprint.MO121887.main
