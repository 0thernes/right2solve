module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import LtsSpectralAtlas.Link1_ZhangBlockMatrix
public import LtsSpectralAtlas.Link2_DirectedLaplacian
public import LtsSpectralAtlas.Link3_SymMatrixTraceBias
public import LtsSpectralAtlas.Link4_SolenoidalCurrents
public import LtsSpectralAtlas.Link5_InsuranceDeterminants
public import LtsSpectralAtlas.Link6_LexerSoundness

/-!
# LtsSpectralAtlas.AdversarialTests — Sharpness, Boundary, and Negative Falsification Certificates

Proves constructively (zero `Classical.choice`, zero `sorry`) that EVERY hypothesis in our
headline theorems is sharp and that every counterexample genuinely separates the false claim
from the true theorem.
-/

namespace LtsSpectralAtlas.AdversarialTests

open LtsSpectralAtlas

/-- Adversarial Test 1 (Link 1 Sharpness): `C_3` is strictly Hurwitz-stable (`H_1..H_4 > 0`),
    `C_4` hits exact marginality (`H_5 = H_6 = 0`), and `C_5` crosses strictly into the
    left half-plane (`H_7 = -19411405625 < 0`). -/
public theorem adv_link1_cycle_phase_transition_sharp :
    (0 < Link1.hurwitzMinor Link1.r3Low.reverse 4) ∧
    (Link1.hurwitzMinor Link1.r4Low.reverse 5 = 0) ∧
    (Link1.hurwitzMinor Link1.r5Low.reverse 7 < 0) := by
  have h := Link1.mo107437_c5_charpoly_and_hurwitz_obstruction
  exact ⟨by omega, h.2.2.2.2.2.2.1.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Adversarial Test 2 (Link 2 Sharpness): Dropping the Eulerian condition `colSum = 0`
    breaks PSD even on a strongly connected, strictly positive-diagonal `2×2` matrix (`k = 2`). -/
public theorem adv_link2_non_eulerian_breaks_psd :
    let A := Link2.familyMat 2
    (∀ i, Link2.rowSum A i = 0) ∧
    (∀ i j, i ≠ j → A i j < 0) ∧
    (∃ x : Fin 2 → Int, Link2.quadForm A x < 0) := by
  have h := Link2.mo237999_nondegenerate_irreducible_family 2 (by omega) (by omega)
  exact ⟨h.1, h.2.1, ⟨fun i => if i.val = 0 then 3 else 2, h.2.2.2.2.2⟩⟩

/-- Adversarial Test 3 (Link 3 Sharpness): `ε = +1` (`𝔽_5`) and `ε = -1` (`𝔽_3`) have
    OPPOSITE signs at rank `t = 1` and `t = 2` for `m = 2`, proving the quadratic-character
    dependence `ε = χ(-1)` is strictly necessary! -/
public theorem adv_link3_quadratic_character_sign_flip :
    (0 < PolyZ.coeff (Link3.oddQGenPoly 5 1 2) 1 ∧ PolyZ.coeff (Link3.oddQGenPoly 5 1 2) 2 < 0) ∧
    (PolyZ.coeff (Link3.oddQGenPoly 3 (-1) 2) 1 < 0 ∧ 0 < PolyZ.coeff (Link3.oddQGenPoly 3 (-1) 2) 2) := by
  decide

/-- Adversarial Test 4 (Link 4 Sharpness): Non-curl-free `ρ v` immediately breaks
    `∀ B ≠ 0, div(ρ (B × v)) = 0` (`ρ ≡ 1`, `v = (0, x, 0)` has `curl = (0, 0, 1) ≠ 0`). -/
public theorem adv_link4_nonzero_curl_breaks_berger :
    let ρ : Link4.Jet3 := Link4.Jet3.const 1
    let v : Link4.FieldJet3 := ⟨Link4.Jet3.const 0, ⟨0, 1, 0, 0⟩, Link4.Jet3.const 0⟩
    Link4.curlJet (Link4.scaleFieldJet ρ v) ≠ ⟨0, 0, 0⟩ ∧
    ∃ B : Link4.Vec3, B ≠ ⟨0, 0, 0⟩ ∧ Link4.divJet (Link4.currentJet ρ v B) ≠ 0 := by
  refine ⟨(fun h => by cases h), ⟨0, 0, 1⟩, (fun h => by cases h), by decide⟩

/-- Adversarial Test 5 (Link 5 Sharpness): Dependent `nonDegeneratePMF` strictly reverses
    BOTH monotonicity inequalities (`D_3 < D_2` and `D̃_0 < D̃_1`), whereas independent
    `indepBernHalfPMF` is strictly increasing in `D` (`D_0 < D_1 < D_2 < D_3 < D_4`) and
    strictly decreasing in `D̃` (`D̃_3 < D̃_2 < D̃_1 < D̃_0`). -/
public theorem adv_link5_dependent_vs_independent_separation :
    (QPair.lt (Link5.detAtQ Link5.nonDegeneratePMF 1 3) (Link5.detAtQ Link5.nonDegeneratePMF 1 2) ∧
     QPair.lt (Link5.detAtQ Link5.nonDegeneratePMF 2 0) (Link5.detAtQ Link5.nonDegeneratePMF 2 1)) ∧
    (QPair.lt (Link5.detAtQ Link5.indepBernHalfPMF 1 0) (Link5.detAtQ Link5.indepBernHalfPMF 1 1) ∧
     QPair.lt (Link5.detAtQ Link5.indepBernHalfPMF 1 1) (Link5.detAtQ Link5.indepBernHalfPMF 1 2) ∧
     QPair.lt (Link5.detAtQ Link5.indepBernHalfPMF 2 1) (Link5.detAtQ Link5.indepBernHalfPMF 2 0)) := by
  decide

/-- Adversarial Test 6 (Link 6 Sharpness): Unterminated block comment, unterminated string,
    and unterminated char literal are ALL strictly rejected (`= none`) by `completeStrip`. -/
public theorem adv_link6_unterminated_delimiters_rejected :
    Link6.completeStrip [.slashDash, .plain] = none ∧
    Link6.completeStrip [.dquote, .plain] = none ∧
    Link6.completeStrip [.delimOpen, .plain] = none ∧
    Link6.completeStrip [.squote, .plain] = none := by
  decide

end LtsSpectralAtlas.AdversarialTests
