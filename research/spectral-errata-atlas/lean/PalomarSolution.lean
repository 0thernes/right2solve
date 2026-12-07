module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas

/-!
# PalomarSolution — Complete Zero-`sorry`, Zero-`Classical.choice` Proofs of All 22 Palomar Targets

Matches every declaration in `PalomarChallenge.lean` verbatim with strictly constructive proofs
(max axiom ceiling `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).
-/

namespace LtsSpectralAtlas.Palomar

open LtsSpectralAtlas

-- Link 1: `mo-107437` Erratum & Exact Spectral Phase Diagram of Zhang's Block Matrix

public theorem prove_l1a_lts_degenerate_witness :
    (∀ i j : Fin 1, Link1.ltsZeroAdj i j = 0) ∧
    (∀ r c : Fin 1 ⊕ Fin 1, Link1.blockM Link1.ltsZeroAdj r c = 0) ∧
    (∀ (v : Fin 1 ⊕ Fin 1 → GaussInt) (r : Fin 1 ⊕ Fin 1),
      Link1.blockMulVecG Link1.ltsZeroAdj v r = 0) :=
  Link1.mo107437_lts_degenerate_witness_certificate

public theorem prove_l1b_zhang_universal_quadratic_pencil :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) (d : Int),
      (∀ i, Link1.rowSum A i = d) →
      (∀ j, Link1.colSum A j = d) →
      ∀ (v : Fin n → GaussInt) (mu lam : GaussInt),
        (∀ i, GaussInt.gSum (fun j => GaussInt.ofInt (A i j) * v j) = mu * v i) →
        Link1.fiberCharPoly d mu lam = 0 →
        ∀ r, Link1.blockMulVecG A (Link1.fiberLift d mu lam v) r = lam * Link1.fiberLift d mu lam v r :=
  fun A d hrow hcol v mu lam heig hpoly =>
    Link1.zhang_universal_quadratic_pencil A d hrow hcol v mu lam heig hpoly

public theorem prove_l1c_zhang_exact_hurwitz_boundary :
    ∀ (R u y w : Int),
      (R + u) * w = -(2 * u * y) →
      (R + u) * (R + u) * (-(w * w) - y * w + (u * u - y * y)) = -Link1.hurwitzBoundary R u y :=
  Link1.zhang_exact_hurwitz_boundary

public theorem prove_l1d_zhang_unit_circle_factorization :
    ∀ (R u y : Int),
      (R - u) * (R - u) + y * y = R * R →
      Link1.hurwitzBoundary R u y = 2 * u * (R - u) * (2 * u * u + R * R) :=
  Link1.zhang_unit_circle_factorization

public theorem prove_l1e_zhang_unit_circle_sign_dichotomy :
    ∀ (R u y : Int),
      0 < R → 0 < u → (R - u) * (R - u) + y * y = R * R →
      (R < u → Link1.hurwitzBoundary R u y < 0) ∧
      (R = u → Link1.hurwitzBoundary R u y = 0) ∧
      (u < R → 0 < Link1.hurwitzBoundary R u y) :=
  Link1.zhang_unit_circle_sign_dichotomy

public theorem prove_l1f_zhang_undirected_real_spectrum_stable :
    ∀ (R u : Int), 0 < R → 0 < u → Link1.hurwitzBoundary R u 0 < 0 :=
  Link1.zhang_undirected_real_spectrum_stable

public theorem prove_l1g_c4_nondegenerate_eigenvector_refutation :
    (∀ i j : Fin 4, Link1.cycleAdj 4 i j = 0 ∨ Link1.cycleAdj 4 i j = 1) ∧
    (∀ i : Fin 4, Link1.cycleAdj 4 i i = 0) ∧
    (∀ i : Fin 4, Link1.rowSum (Link1.cycleAdj 4) i = 1) ∧
    (∀ j : Fin 4, Link1.colSum (Link1.cycleAdj 4) j = 1) ∧
    (∀ u v : Fin 4, Link1.DirReach (Link1.cycleAdj 4) u v) ∧
    (Link1.c4BlockEigNegI (.inl ⟨0, by omega⟩) ≠ 0) ∧
    (∀ r : Fin 4 ⊕ Fin 4, Link1.blockMulVecG (Link1.cycleAdj 4) Link1.c4BlockEigNegI r = ⟨0, -1⟩ * Link1.c4BlockEigNegI r) ∧
    (Link1.c4BlockEigPosI (.inl ⟨0, by omega⟩) ≠ 0) ∧
    (∀ r : Fin 4 ⊕ Fin 4, Link1.blockMulVecG (Link1.cycleAdj 4) Link1.c4BlockEigPosI r = ⟨0, 1⟩ * Link1.c4BlockEigPosI r) :=
  Link1.mo107437_c4_nondegenerate_eigenvector_refutation

public theorem prove_l1h_c5_charpoly_and_hurwitz_obstruction :
    (PolyZ.mul [0, 1, 1] Link1.r2Low = Link1.cycleCharPolyPlus 2) ∧
    (PolyZ.mul [0, 1, 1] Link1.r3Low = Link1.cycleCharPolyPlus 3) ∧
    (PolyZ.mul [0, 1, 1] Link1.r4Low = Link1.cycleCharPolyPlus 4) ∧
    (PolyZ.mul [0, 1, 1] Link1.r5Low = Link1.cycleCharPolyPlus 5) ∧
    (Link1.hurwitzMinor Link1.r2Low.reverse 1 = 3 ∧ Link1.hurwitzMinor Link1.r2Low.reverse 2 = 12) ∧
    (Link1.hurwitzMinor Link1.r3Low.reverse 1 = 5 ∧ Link1.hurwitzMinor Link1.r3Low.reverse 2 = 38 ∧
     Link1.hurwitzMinor Link1.r3Low.reverse 3 = 231 ∧ Link1.hurwitzMinor Link1.r3Low.reverse 4 = 2079) ∧
    (Link1.hurwitzMinor Link1.r4Low.reverse 4 = 37632 ∧ Link1.hurwitzMinor Link1.r4Low.reverse 5 = 0 ∧
     Link1.hurwitzMinor Link1.r4Low.reverse 6 = 0) ∧
    (Link1.hurwitzMinor Link1.r5Low.reverse 6 = 1064026350 ∧
     Link1.hurwitzMinor Link1.r5Low.reverse 7 = -19411405625 ∧
     Link1.hurwitzMinor Link1.r5Low.reverse 8 = -485285140625 ∧
     Link1.hurwitzMinor Link1.r5Low.reverse 7 < 0) :=
  Link1.mo107437_c5_charpoly_and_hurwitz_obstruction

-- Link 2: `mo-237999` Erratum & Complete Directed Laplacian PSD / Kernel Dichotomy

public theorem prove_l2a_psd_iff_eulerian :
    ∀ {n : Nat} (A : Fin n → Fin n → Int),
      (∀ i, Link2.rowSum A i = 0) →
      (∀ i j, i ≠ j → A i j ≤ 0) →
      ((∀ x : Fin n → Int, 0 ≤ Link2.quadForm A x) ↔ (∀ k : Fin n, Link2.colSum A k = 0)) :=
  fun A hrow hoff => Link2.mo237999_psd_iff_eulerian A hrow hoff

public theorem prove_l2b_strongly_connected_kernel_dim_one :
    ∀ {n : Nat} (_hn : 0 < n) (A : Fin n → Fin n → Int),
      (∀ i, Link2.rowSum A i = 0) →
      (∀ i j, i ≠ j → A i j ≤ 0) →
      (∀ u v : Fin n, Link2.Reachable A u v) →
      ∀ (v : Fin n → Int), (∀ i, Link2.mulVec A v i = 0) →
        ∀ i j : Fin n, v i = v j :=
  fun hn A hrow hoff hsc v hker =>
    Link2.mo237999_strongly_connected_kernel_dim_one hn A hrow hoff hsc v hker

public theorem prove_l2c_weakly_connected_no_zero_row_kernel_dim_two :
    (∀ i : Fin 5, Link2.rowSum Link2.mat5 i = 0) ∧
    (∀ i j : Fin 5, i ≠ j → Link2.mat5 i j ≤ 0) ∧
    (∀ i : Fin 5, 0 < Link2.mat5 i i) ∧
    (∀ (S : Fin 5 → Bool),
      (∃ i, S i = true) → (∃ j, S j = false) →
      ∃ i j : Fin 5, S i ≠ S j ∧ (Link2.mat5 i j ≠ 0 ∨ Link2.mat5 j i ≠ 0)) ∧
    (∀ i : Fin 5, Link2.mulVec Link2.mat5 Link2.kerVec1 i = 0) ∧
    (∀ i : Fin 5, Link2.mulVec Link2.mat5 Link2.kerVec2 i = 0) ∧
    (∀ a b : Int, (∀ i : Fin 5, a * Link2.kerVec1 i + b * Link2.kerVec2 i = 0) → a = 0 ∧ b = 0) :=
  Link2.mo237999_weakly_connected_no_zero_row_kernel_dim_two

-- Link 3: `mo-298064` Erratum & Exact Finite-Field Symmetric Matrix Rank-Trace Bias Law

public theorem prove_l3a_congruence_orbit_and_trace_shift :
    ∀ {m : Nat} (c : Int) (u v : Fin m → Int) (N : Fin m → Fin m → Int),
      (∀ i j : Fin (m + 1),
        Link3.matMul (Link3.matMul (Link3.shearMat c u) (Link3.borderMat v N))
          (fun r s => Link3.shearMat c u s r) i j =
        Link3.borderMat v (Link3.shiftedSub c u v N) i j) ∧
      Link3.traceInt (Link3.borderMat v (Link3.shiftedSub c u v N)) =
        Link3.traceInt (Link3.borderMat v N) + 2 * c * Link3.dotInt u v :=
  fun c u v N =>
    ⟨Link3.mo298064_congruence_orbit_exact c u v N,
     Link3.mo298064_congruence_orbit_trace_shift c u v N⟩

public theorem prove_l3b_char2_trace_bilinear_identity :
    ∀ {m : Nat} (M : Fin m → Fin m → Int),
      (∀ i j, M i j = M j i) →
      (finSum (fun i => finSum (fun j => M i j)) - Link3.traceInt M) % 2 = 0 :=
  fun M hsym => Link3.mo298064_char2_trace_bilinear_identity M hsym

public theorem prove_l3c_odd_dim_pair_factorization :
    ∀ (q eps : Int), eps * eps = 1 →
      ∀ (s t : Nat),
        PolyZ.coeff (Link3.oddQGenPoly q eps (2 * s + 1)) t =
        PolyZ.coeff (PolyZ.mul (Link3.evenPairProd q s) [1, -1]) t :=
  Link3.mo298064_odd_dim_pair_factorization

public theorem prove_l3d_universal_sign_violations :
    ∀ (q eps : Int), 3 ≤ q → eps * eps = 1 →
      (∀ s : Nat, PolyZ.coeff (Link3.oddQGenPoly q eps (2 * s + 1)) 0 = 1 ∧
                  PolyZ.coeff (Link3.oddQGenPoly q eps (2 * s + 1)) 1 = -1) ∧
      (eps = 1 → PolyZ.coeff (Link3.oddQGenPoly q eps 2) 2 = -q ∧
                 PolyZ.coeff (Link3.oddQGenPoly q eps 2) 2 < 0) ∧
      (eps = -1 → PolyZ.coeff (Link3.oddQGenPoly q eps 2) 1 = -(q + 1) ∧
                  PolyZ.coeff (Link3.oddQGenPoly q eps 2) 1 < 0) ∧
      (PolyZ.coeff (Link3.oddQGenPoly q eps 3) 2 = -(q * q) ∧
       PolyZ.coeff (Link3.oddQGenPoly q eps 3) 2 < 0) :=
  Link3.mo298064_universal_sign_violations

public theorem prove_l3e_exhaustive_finite_field_certificates :
    (Link3.countSymRankTrace 2 1 1 0 = 0 ∧ Link3.countSymRankTrace 2 1 1 1 = 1) ∧
    (Link3.exactDeltaVec 2 2 = [1, -1, 0]) ∧
    (Link3.countSymRankTrace 2 3 3 0 = 12 ∧ Link3.countSymRankTrace 2 3 3 1 = 16 ∧
     Link3.exactDeltaVec 2 3 = [1, -1, 4, -4]) ∧
    (Link3.exactDeltaVec 3 2 = [1, -4, 3] ∧ Link3.exactDeltaVec 3 2 = Link3.oddQGenPoly 3 (-1) 2) ∧
    (Link3.countSymRankTrace 3 3 2 0 = 72 ∧ Link3.countSymRankTrace 3 3 2 1 = 81 ∧
     Link3.exactDeltaVec 3 3 = [1, -1, -9, 9] ∧ Link3.exactDeltaVec 3 3 = Link3.oddQGenPoly 3 (-1) 3) ∧
    (Link3.countSymRankTrace 5 2 2 0 = 16 ∧ Link3.countSymRankTrace 5 2 2 1 = 21 ∧
     Link3.countSymRankTrace 5 2 2 2 = 21 ∧ Link3.countSymRankTrace 5 2 2 3 = 21 ∧
     Link3.countSymRankTrace 5 2 2 4 = 21 ∧
     Link3.exactDeltaVec 5 2 = [1, 4, -5] ∧ Link3.exactDeltaVec 5 2 = Link3.oddQGenPoly 5 1 2) :=
  Link3.mo298064_exhaustive_finite_field_certificates

-- Link 4: `mo-331165` Erratum & Exact 1-Jet Classification of Berger's Solenoidal Currents

public theorem prove_l4a_berger_divergence_iff_curl_free :
    ∀ (ρ : Link4.Jet3) (v : Link4.FieldJet3),
      (∀ B : Link4.Vec3, B ≠ ⟨0, 0, 0⟩ → Link4.divJet (Link4.currentJet ρ v B) = 0) ↔
        Link4.curlJet (Link4.scaleFieldJet ρ v) = ⟨0, 0, 0⟩ :=
  Link4.berger_divergence_iff_curl_free

public theorem prove_l4b_berger_infinite_nondegenerate_orthogonal_family :
    ∀ (α β x : Int), α ≠ 0 → β ≠ 0 → x ≠ 0 →
      let D : Int := 1 + α * α * (x * x)
      let ρ : Link4.Jet3 := ⟨D, 2 * α * α * x, 0, 0⟩
      let v : Link4.FieldJet3 := ⟨Link4.Jet3.const 0, ⟨β * D, -(2 * α * α * β * x), 0, 0⟩, Link4.Jet3.const 0⟩
      (1 ≤ D) ∧
      (Link4.gradJet ρ ≠ ⟨0, 0, 0⟩) ∧
      (∀ B : Link4.Vec3, Link4.divJet (Link4.currentJet ρ v B) = 0) ∧
      (Link4.dotVec ⟨v.fx.val, v.fy.val, v.fz.val⟩ (Link4.gradJet ρ) = 0) ∧
      (∀ a : Int, ¬ (v.fx.val = a * (Link4.gradJet ρ).x ∧ v.fy.val = a * (Link4.gradJet ρ).y ∧ v.fz.val = a * (Link4.gradJet ρ).z)) :=
  Link4.berger_infinite_nondegenerate_orthogonal_family

-- Link 5: `mo-217457` Erratum & Non-Degenerate Insurance Determinant Dichotomy

public theorem prove_l5a_nondegenerate_strict_refutation :
    QPair.eqv (Link5.totalWeight Link5.nonDegeneratePMF) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (Link5.massA Link5.nonDegeneratePMF 0) ∧
    QPair.lt (Link5.massA Link5.nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (Link5.massB Link5.nonDegeneratePMF 0) ∧
    QPair.lt (Link5.massB Link5.nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (Link5.massC Link5.nonDegeneratePMF 0) ∧
    QPair.lt (Link5.massC Link5.nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.lt (QPair.ofInt 0) (Link5.massS Link5.nonDegeneratePMF 0) ∧
    QPair.lt (Link5.massS Link5.nonDegeneratePMF 0) (QPair.ofInt 1) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 1 0) (QPair.ofInt 1) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 1 1) (QPair.mkPos 9 4) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 1 2) (QPair.ofInt 3) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 1 3) (QPair.mkPos 7 3) ∧
    QPair.lt (Link5.detAtQ Link5.nonDegeneratePMF 1 3) (Link5.detAtQ Link5.nonDegeneratePMF 1 2) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 2 0) (QPair.ofInt (-2)) ∧
    QPair.eqv (Link5.detAtQ Link5.nonDegeneratePMF 2 1) (QPair.mkPos (-7) 4) ∧
    QPair.lt (Link5.detAtQ Link5.nonDegeneratePMF 2 0) (Link5.detAtQ Link5.nonDegeneratePMF 2 1) :=
  Link5.mo217457_nondegenerate_strict_refutation

public theorem prove_l5b_independent_bern_half_geometric_growth :
    QPair.eqv (Link5.totalWeight Link5.indepBernHalfPMF) (QPair.ofInt 1) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 1 0) (QPair.ofInt 1) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 1 1) (QPair.ofInt 4) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 1 2) (QPair.ofInt 28) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 1 3) (QPair.ofInt 196) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 1 4) (QPair.ofInt 1372) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 2 0) (QPair.ofInt (-3)) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 2 1) (QPair.ofInt (-16)) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 2 2) (QPair.ofInt (-112)) ∧
    QPair.eqv (Link5.detAtQ Link5.indepBernHalfPMF 2 3) (QPair.ofInt (-784)) :=
  Link5.mo217457_independent_bern_half_geometric_growth

-- Link 6: Formal Automaton Lexer Soundness for Pre-Compile Proof Gates

public theorem prove_l6a_naive_strip_unsound_and_unbounded_spoofing :
    ((∃ out : List Link6.Tok, Link6.completeStrip Link6.abstractDesyncStream = some out ∧ Link6.Tok.banned ∈ out) ∧
     (Link6.Tok.banned ∉ Link6.naiveStrip Link6.abstractDesyncStream)) ∧
    (∀ N : Nat,
      (∃ out : List Link6.Tok, Link6.completeStrip (Link6.spoofStream N) = some out ∧ out.length = N + 3) ∧
      Link6.prooflenNoDelimLen (Link6.spoofStream N) = 1) :=
  ⟨Link6.naive_strip_unsound_missing_char_mode, Link6.naive_length_unbounded_spoofing⟩

public theorem prove_l6b_complete_strip_idempotent :
    ∀ (ts out : List Link6.Tok),
      Link6.completeStrip ts = some out →
      Link6.completeStrip out = some out :=
  Link6.complete_strip_idempotent

end LtsSpectralAtlas.Palomar
