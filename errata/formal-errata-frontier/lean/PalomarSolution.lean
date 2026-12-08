module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LTSFormalErrata

/-!
# Palomar Module-System Verified Solution (`PalomarSolution.lean`)

Zero-`sorry`, zero-Mathlib, zero-`Classical.choice` `module`-encapsulated proofs
matching `PalomarChallenge.lean` and exported through all six Lean 4.35.0 kernels.
-/

@[expose] public section

namespace Palomar

open LTSFormalErrata.OrderInvariantRepair
open LTSFormalErrata.PolarityCollapse
open LTSFormalErrata.ManinRepair
open LTSFormalErrata.BostTopologyRepair
open LTSFormalErrata.HolyhedronRepair
open LTSFormalErrata.LintAndPlaceholderSoundness
open LTSFormalErrata.QuantumAuditBridge
open LTSFormalErrata.LeanSyntaxHazardsRepair
open LTSFormalErrata.DiophantineAndArithmeticFrontier

theorem main_e1_order_invariant_collapse_tw0 :
    (¬ IsOrderInvariant ltsPhi) ∧
    (∀ (c : Nat) (φ : OrdSentence c), IsOrderInvariant φ →
      ∀ (n : Nat) (col : Fin n → Fin c → Bool) (ord : FinLinOrd n),
        evalOrd col ord.lt emptyEnv φ = evalPure col emptyEnv (elimOrder c φ)) :=
  ⟨repaired_lts_phi_not_order_invariant, order_invariant_fo_collapse_tw0⟩

theorem main_e2_e3_polarity_duality_and_cyclotomic :
    (∀ (α β : Type), α →
      (∃ e : LeakyPositiveEnvelope α, e.claim) ∧
      ¬ (∀ m : LeakyNegativeInterface α β, ∀ a : α, ∃ b : β, m.rel a b)) ∧
    (∀ (n : Nat) (x : Int), (x - 1) * evalPoly (geomPoly n) x = x ^ n - 1) :=
  ⟨curry_howard_polarity_duality, cyclotomic_geom_factorization⟩

theorem main_e4_manin_repair_and_bounds :
    (∀ M : Nat, 2 ≤ M → ¬ (M ^ 2 ≤ 2 * degenerateZeroLocusCount M)) ∧
    (∀ M : Nat, ((range1 M).map (fun d => coprimeGrid (M / d))).sum = M * M) ∧
    (∀ M : Nat, 1 ≤ M →
      p1Count M = 4 * totientSum M ∧
      M * M + 4 ≤ 2 * p1Count M ∧ p1Count M ≤ 2 * (M * M) + 2) :=
  ⟨lts_manin_n1_violates_linear_growth,
   dirichlet_coprime_partition,
   fun M hM =>
     let ⟨hlo, hhi⟩ := manin_p1_linear_growth_bounds M hM
     ⟨p1Count_eq_four_totientSum M hM, hlo, hhi⟩⟩

theorem main_e5_bost_topology_repair :
    (¬ IsT0 (indiscreteTopo 2)) ∧
    (∀ (n : Nat) (τ : FinTopo n), IsT1 τ → IsDiscrete τ) ∧
    (∀ (n : Nat) (τ : FinTopo n), IsT1 τ → IsConnected τ → n ≤ 1) :=
  ⟨indiscrete_two_not_t0,
   fun _ τ h => finite_t1_implies_discrete τ h,
   fun _ τ h1 h2 => finite_t1_connected_card_le_one τ h1 h2⟩

theorem main_e6_holyhedron_repair :
    (∀ (Pt : Type) (S : SegmentModel Pt) (n : Nat) (v : Fin n → Pt),
      ¬ BuggySimplePolygon S n v) ∧
    (∀ n : Nat, 3 ≤ n → ¬ repairedNonAdj n 0 (n - 1)) ∧
    (∃ _f : RepairedPuncturedFace 4 4, True) :=
  ⟨fun _ S n v => lts_holyhedron_buggy_vacuous S n v,
   repaired_guard_excludes_wraparound,
   repaired_punctured_face_exists⟩

theorem main_e7_e8_lint_and_placeholder_soundness :
    (∀ (tid : String) (targetInline premise : PropAST) (k : Nat),
      repairedReductionLint {
        targetId := tid, targetInline := targetInline,
        hyp1 := .imp premise targetInline, hyp2 := premise,
        proofBody := .substantive k
      } = false) ∧
    (∀ {P T : Prop}, P → ((P → T) ↔ T)) :=
  ⟨repaired_lint_rejects_disguised_inline_mp, fun hp => mp_reduction_zero_deductive_gain hp⟩

theorem main_e9_quantum_sic_and_purity :
    (∀ i j : Fin 4, qubitOverlap6 i j = if i = j then 6 else 2) ∧
    (∀ i j : Fin 9, Eis.normSq (eisInner (hesseSIC i) (hesseSIC j)) = if i = j then 4 else 1) ∧
    (∀ r s : Fin 3, hesseFrameEntry r s = if r = s then ⟨6, 0⟩ else Eis.zero) ∧
    (∀ ps : List Int, intSum ps * intSum ps ≤ (ps.length : Int) * intSumSq ps) :=
  ⟨qubit_sic_equiangular, hesse_sic_equiangular, hesse_sic_completeness, cauchy_schwarz_purity_floor⟩

theorem main_link8_syntax_hazards :
    (∀ a b c : Nat, a ≤ b → 1 ≤ c → a - b < c) ∧
    (¬ ∀ n d : Nat, n / d = 0 → n < d) ∧
    (∀ n d : Nat, 0 < d → (n / d = 0 ↔ n < d)) ∧
    ((False → (False ↔ False)) ∧ ¬ ((False → False) ↔ False)) ∧
    (∀ xs : List Nat, xs ≠ [] → ∃ m, m ∈ xs ∧ m = listSup xs) :=
  link8_syntax_hazards_soundness

theorem main_link9_diophantine_frontier :
    (∀ N : Nat, ∃ x y z : Nat, N < z ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ x ≠ z ∧ x ^ y * y ^ z = z ^ x) ∧
    (∀ b m k : Nat, k ^ m = (b + m + 1) ^ b * b →
      ((b + m + 1) * k) ^ (b * k) * (b * k) ^ k = k ^ ((b + m + 1) * k)) ∧
    ((mseTuple.all fun a => Nat.gcd a 30 == 1) = true ∧
      ((List.range 7).all fun r => mseTuple.any fun a => a % 7 == r) = true) ∧
    (∀ n d p : Nat, d ∣ n → 2 ≤ p → d * p ∣ n * p ^ (p - 1)) :=
  link9_diophantine_and_arithmetic_frontier

end Palomar
