<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Lean Blueprint — `lts-spectral-errata-atlas`

This blueprint maps every prose theorem in `paper/main.tex` (`dist/Donahue_2026_lts_spectral_errata_atlas.pdf`) to its exact zero-Mathlib Lean 4.35.0 formalization in `lean/LtsSpectralAtlas/` and signature-matched target in `lean/PalomarSolution.lean`. Every listed declaration has been audited by `lean/VerifyAxioms.lean` (`results/lean_axioms_verbatim.txt`) with **zero `Classical.choice`** and **zero `sorryAx`** and independently re-checked by six distinct Lean kernels (`results/six_kernel_report.json`).

## Dependency & Verification Graph (Exact Verbatim Axiom Footprints)

| Paper Theorem | Link / Problem | Lean Module | Palomar Target (`LtsSpectralAtlas.Palomar.*`) | Exact Axioms (`#print axioms`) | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Audit Table 1 (`mo-107437`) | Link 1 (LTS witness) | `Link1_ZhangBlockMatrix.lean` | `prove_l1a_lts_degenerate_witness` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.1 | Link 1 (Pencil lift) | `Link1_ZhangBlockMatrix.lean` | `prove_l1b_zhang_universal_quadratic_pencil` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.2(1) | Link 1 (Hurwitz curve) | `Link1_ZhangBlockMatrix.lean` | `prove_l1c_zhang_exact_hurwitz_boundary` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.2(2) | Link 1 (Unit circle) | `Link1_ZhangBlockMatrix.lean` | `prove_l1d_zhang_unit_circle_factorization` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.2(2) | Link 1 (Sign dichotomy) | `Link1_ZhangBlockMatrix.lean` | `prove_l1e_zhang_unit_circle_sign_dichotomy` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.2(3) | Link 1 (Undirected) | `Link1_ZhangBlockMatrix.lean` | `prove_l1f_zhang_undirected_real_spectrum_stable` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.3(1) | Link 1 ($C_4$ $\pm i$) | `Link1_ZhangBlockMatrix.lean` | `prove_l1g_c4_nondegenerate_eigenvector_refutation` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 3.3(2) | Link 1 ($C_5$ $H_7<0$) | `Link1_ZhangBlockMatrix.lean` | `prove_l1h_c5_charpoly_and_hurwitz_obstruction` | `[propext]` | Verified (6 kernels) |
| Theorem 4.1 | Link 2 (PSD $\iff$ Eulerian) | `Link2_DirectedLaplacian.lean` | `prove_l2a_psd_iff_eulerian` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 4.2(1) | Link 2 (SC $\Rightarrow \dim\ker=1$) | `Link2_DirectedLaplacian.lean` | `prove_l2b_strongly_connected_kernel_dim_one` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 4.2(2) | Link 2 ($5\times 5$ weak) | `Link2_DirectedLaplacian.lean` | `prove_l2c_weakly_connected_no_zero_row_kernel_dim_two` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 5.1 | Link 3 (Shear orbit) | `Link3_SymMatrixTraceBias.lean` | `prove_l3a_congruence_orbit_and_trace_shift` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 5.2(4) | Link 3 (Char-2 trace) | `Link3_SymMatrixTraceBias.lean` | `prove_l3b_char2_trace_bilinear_identity` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 5.2(1) | Link 3 (Odd-dim $\varepsilon$-indep.) | `Link3_SymMatrixTraceBias.lean` | `prove_l3c_odd_dim_pair_factorization` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 5.2(3) | Link 3 (Sign violations) | `Link3_SymMatrixTraceBias.lean` | `prove_l3d_universal_sign_violations` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Remark 5.3 | Link 3 (Exhaustive $\F_2,\F_3,\F_5$) | `Link3_SymMatrixTraceBias.lean` | `prove_l3e_exhaustive_finite_field_certificates` | `[propext]` | Verified (6 kernels) |
| Theorem 6.1(1) | Link 4 (1-jet PDE) | `Link4_SolenoidalCurrents.lean` | `prove_l4a_berger_divergence_iff_curl_free` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 6.1(2) | Link 4 (Orthogonal family) | `Link4_SolenoidalCurrents.lean` | `prove_l4b_berger_infinite_nondegenerate_orthogonal_family` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 7.1(1) | Link 5 (3-atom refute) | `Link5_InsuranceDeterminants.lean` | `prove_l5a_nondegenerate_strict_refutation` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 7.1(2) | Link 5 ($\mathrm{Bern}(1/2)^3$) | `Link5_InsuranceDeterminants.lean` | `prove_l5b_independent_bern_half_geometric_growth` | `[propext, Quot.sound]` | Verified (6 kernels) |
| Theorem 8.1(1--2) | Link 6 (Desync & spoof) | `Link6_LexerSoundness.lean` | `prove_l6a_naive_strip_unsound_and_unbounded_spoofing` | `[propext]` | Verified (6 kernels) |
| Theorem 8.1(3) | Link 6 (Idempotence) | `Link6_LexerSoundness.lean` | `prove_l6b_complete_strip_idempotent` | `[propext, Quot.sound]` | Verified (6 kernels) |

Additional audited library theorems (`VerifyAxioms.lean`, 16 supplementary declarations):
- `Link2.mo237999_nondegenerate_irreducible_family`, `Link3.mo298064_zero_sum_conservation`, `Link4.mo331165_lts_constant_witness_degenerate`, `Link5.mo217457_lts_degenerate_zero_claims_certificate`: `[propext, Quot.sound]`
- `NonVacuity.nonvacuity_link3_sym_trace_bias`, `AdversarialTests.adv_link3_quadratic_character_sign_flip`, `AdversarialTests.adv_link4_nonzero_curl_breaks_berger`: **zero axioms** (`does not depend on any axioms`)
- Remaining 5 non-vacuity and 4 adversarial certificates: `[propext]` or `[propext, Quot.sound]`.

## Dependency Flow (Mermaid)

```mermaid
graph TD
    Core[Core.lean] --> L1[Link1_ZhangBlockMatrix.lean]
    Core --> L2[Link2_DirectedLaplacian.lean]
    Core --> L3[Link3_SymMatrixTraceBias.lean]
    Core --> L4[Link4_SolenoidalCurrents.lean]
    Core --> L5[Link5_InsuranceDeterminants.lean]
    Core --> L6[Link6_LexerSoundness.lean]
    L1 --> NV[NonVacuity.lean]
    L2 --> NV
    L3 --> NV
    L4 --> NV
    L5 --> NV
    L6 --> NV
    L1 --> AT[AdversarialTests.lean]
    L2 --> AT
    L3 --> AT
    L4 --> AT
    L5 --> AT
    L6 --> AT
    NV --> Agg[LtsSpectralAtlas.lean]
    AT --> Agg
    Agg --> Sol[PalomarSolution.lean]
    Agg --> Ax[VerifyAxioms.lean]
    Sol --> Ax
```
