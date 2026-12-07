<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# The Spectral Errata Atlas (`lts-spectral-errata-atlas`)

Reproducible three-site forensic errata audit of Left to Solve paired with six linked zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 structural theorems independently verified across six Lean kernels and nine polyglot execution engines.

[![Status: Active](https://img.shields.io/badge/status-active-brightgreen.svg)](ROADMAP.md)
[![Version: 1.0.0](https://img.shields.io/badge/version-1.0.0-blue.svg)](VERSION)
[![Lean: 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero%20Mathlib)-informational.svg)](lean/lean-toolchain)
[![Code License: Apache-2.0](https://img.shields.io/badge/code%20license-Apache--2.0-green.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/docs%20license-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![Peer Review: Not Peer Reviewed](https://img.shields.io/badge/peer%20review-not%20peer%20reviewed-orange.svg)](LIMITATIONS.md)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA) · ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)  
**Maintenance status:** `status: active` (v1.0.0 frozen release, December 6, 2026).  
**Scope boundary:** Independent preprint and formal verification technical report (**Not peer reviewed**). Claims **0 / 1,900** retirements of major external grand-challenge lists (Mega-Atlas).

![End-to-End Verification Architecture](docs/media/social-preview.png)

## Executive Summary & Four-Layer Epistemic Separation

| Layer | Artifact | Verified Scope | Receipt |
| :--- | :--- | :--- | :--- |
| **Layer 1: Machine-Checked Formal Core** | Zero-Mathlib Lean 4.35.0 (`lean/LtsSpectralAtlas/` + `PalomarSolution.lean`) | **90 public theorems** (`68` library + `22` Palomar signature matches), **38/38** `VerifyAxioms.lean` declarations strictly in `[]` or `[propext, Quot.sound]` (**zero `Classical.choice`**, **zero `sorryAx`**), re-checked by **6 independent Lean kernels** + **2 live negative tamper checks** | [`results/six_kernel_report.json`](results/six_kernel_report.json) |
| **Layer 2: Exact Native Polyglot Oracles** | Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17, ISO C11 + x86-64 NASM ASM, ISO C++20, Exact Python (`Fraction`), Eshkol AOT | **5-way bit-exact FNV-1a64 parity (`70b782493fb2c2c6`)** over **`231,592`** finite-field symmetric matrices (`F_2, F_3, F_4, F_5, F_7`) and **`4,096`** loopless 4-vertex digraphs; **`33,866`** GF(2) ASM ranks cross-checked; Eshkol `ALL_PASS=1` | [`results/polyglot_verification_report.json`](results/polyglot_verification_report.json) |
| **Layer 3: Numerical & Randomized Diagnostics** | Tsotchke Moonlab WASM (MIT), Tsotchke QGTL C11 (MIT), Tsotchke QRNG C11 deterministic mixer (MIT) | Clearly tagged `numerical_approximation` IEEE-754 `float64` checks (`C_4` Fourier residual `3.67e-16`, `CP^7` `pi/2` error `0.0`, `g_tt = 1.25 +- 1.90e-8`, `mo-172684` SPD calibration) + **`120,000`** deterministic classical mixer trials (`0` failures; **not** hardware QRNG) | [`results/moonlab_receipt.json`](results/moonlab_receipt.json), [`results/qgtl_receipt.json`](results/qgtl_receipt.json), [`results/qrng_receipt.json`](results/qrng_receipt.json) |
| **Layer 4: Pinned Forensic Audit & Outreach** | Commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` (`lefttosolve2/open-math-agents`, Dec 6, 2026) | **`110,151`** Lean files scanned (`47,837` proofs, `38,808` statements, `23,506` reductions), **`3,099`** `open_review.json` entries, **`0`** wild exploits, `5` degenerate/golf-corrupted proofs, `3` drift entries, `1` HTTP 404 missing proof, `2` public static-gate defects, `1` embargoed private security finding, `2` valid calibration controls | [`data/lts_forensic_census_c9fb3b6d.json`](data/lts_forensic_census_c9fb3b6d.json), [`outreach/README.md`](outreach/README.md) |

## Quickstart

```bash
# 1. Verify zero-Mathlib Lean 4.35.0 build, VerifyAxioms.lean, all 6 Lean kernels, and dual tamper checks
python scripts/verify_lean_six_kernels.py

# 2. Compile and run all 9 polyglot verification engines (asserting 5-way bit-exact FNV-1a64 parity)
python scripts/run_polyglot_stack.py

# 3. Run falsifiable, negative, Hypothesis property-based, differential, and mutation tests
python -m pytest -v tests/test_all.py

# 4. Run Build Standard v1.2.0 audit and verbatim README axiom lock check
python scripts/check_readme_axioms.py
pwsh -NoProfile -File scripts/Audit-Repo.ps1 -Path .
```

Or run the entire pipeline with one `just` command (`justfile`):

```bash
just reproduce
```

## Usage Examples

See [`examples/quickstart.py`](examples/quickstart.py) for a self-contained runnable example computing all six mathematical links:

```bash
python examples/quickstart.py
```

## Publication White Paper & Lean Blueprint

- **Frozen PDF (15 pages, 0 TeX warnings, 0.00 pt hboxes, 13 live-verified citations):** [`dist/Donahue_2026_lts_spectral_errata_atlas.pdf`](dist/Donahue_2026_lts_spectral_errata_atlas.pdf)
- **Clean-room verified arXiv source bundle:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **LaTeX source & verified bibliography:** [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`results/citations_verification_receipt.json`](results/citations_verification_receipt.json)
- **Lean Blueprint (theorem-to-declaration map):** [`blueprint/README.md`](blueprint/README.md)

## Verbatim Lean 4.35.0 Axiom Audit (`lean/VerifyAxioms.lean`)

The block below is locked byte-for-byte against [`results/lean_axioms_verbatim.txt`](results/lean_axioms_verbatim.txt) by `scripts/check_readme_axioms.py`. Every audited declaration depends strictly on `[]` or a subset of `[propext, Quot.sound]` (**zero `Classical.choice`**, **zero `sorryAx`**, **zero `Lean.ofReduceBool`**):

```text
<!-- AXIOMS_VERBATIM_START -->
'LtsSpectralAtlas.Palomar.prove_l1a_lts_degenerate_witness' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1b_zhang_universal_quadratic_pencil' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1c_zhang_exact_hurwitz_boundary' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1d_zhang_unit_circle_factorization' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1e_zhang_unit_circle_sign_dichotomy' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1f_zhang_undirected_real_spectrum_stable' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1g_c4_nondegenerate_eigenvector_refutation' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l1h_c5_charpoly_and_hurwitz_obstruction' depends on axioms: [propext]
'LtsSpectralAtlas.Palomar.prove_l2a_psd_iff_eulerian' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l2b_strongly_connected_kernel_dim_one' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l2c_weakly_connected_no_zero_row_kernel_dim_two' depends on axioms: [propext,
 Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l3a_congruence_orbit_and_trace_shift' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l3b_char2_trace_bilinear_identity' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l3c_odd_dim_pair_factorization' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l3d_universal_sign_violations' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l3e_exhaustive_finite_field_certificates' depends on axioms: [propext]
'LtsSpectralAtlas.Palomar.prove_l4a_berger_divergence_iff_curl_free' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l4b_berger_infinite_nondegenerate_orthogonal_family' depends on axioms: [propext,
 Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l5a_nondegenerate_strict_refutation' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l5b_independent_bern_half_geometric_growth' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Palomar.prove_l6a_naive_strip_unsound_and_unbounded_spoofing' depends on axioms: [propext]
'LtsSpectralAtlas.Palomar.prove_l6b_complete_strip_idempotent' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Link2.mo237999_nondegenerate_irreducible_family' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Link3.mo298064_zero_sum_conservation' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Link4.mo331165_lts_constant_witness_degenerate' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.Link5.mo217457_lts_degenerate_zero_claims_certificate' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.NonVacuity.nonvacuity_link1_zhang' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.NonVacuity.nonvacuity_link2_eulerian_strongly_connected' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.NonVacuity.nonvacuity_link3_sym_trace_bias' does not depend on any axioms
'LtsSpectralAtlas.NonVacuity.nonvacuity_link4_solenoidal' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.NonVacuity.nonvacuity_link5_pmfs' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.NonVacuity.nonvacuity_link6_lexer' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.AdversarialTests.adv_link1_cycle_phase_transition_sharp' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.AdversarialTests.adv_link2_non_eulerian_breaks_psd' depends on axioms: [propext, Quot.sound]
'LtsSpectralAtlas.AdversarialTests.adv_link3_quadratic_character_sign_flip' does not depend on any axioms
'LtsSpectralAtlas.AdversarialTests.adv_link4_nonzero_curl_breaks_berger' does not depend on any axioms
'LtsSpectralAtlas.AdversarialTests.adv_link5_dependent_vs_independent_separation' depends on axioms: [propext,
 Quot.sound]
'LtsSpectralAtlas.AdversarialTests.adv_link6_unterminated_delimiters_rejected' depends on axioms: [propext]
<!-- AXIOMS_VERBATIM_END -->
```

## Six Independent Lean Kernels (`results/six_kernel_report.json`)

| # | Kernel / Verification Check | Scope Verified | Status |
| :--- | :--- | :--- | :--- |
| 1 | `leanprover/lean4:v4.35.0` (`lake build`) | Full library + `PalomarSolution` (`90` public theorems) | PASS (`0.34s`) |
| 2 | `leanchecker --fresh PalomarSolution` | Full environment re-checked from scratch | PASS (`142.58s`) |
| 3 | `leanchecker-paranoid --fresh PalomarSolution` | Strict paranoid kernel mode | PASS (`154.90s`) |
| 4 | `con-leche --verified` (Rust, via `leanexport`) | `58,832` exported declarations (`336.12 MiB` NDJSON) | PASS (`33.04s`) |
| 5 | `con-ron --verified` (Rust arena-DAG) | `58,832` exported declarations (`336.12 MiB` NDJSON) | PASS (`21.39s`) |
| 6 | `nanoda_bin` (Rust `nanoda_lib` kernel) | `60,301` declarations, `0` typechecker errors | PASS (`119.89s`) |
| T1 | Live negative tamper: `sorry` injection | `PalomarSolution.lean` | CAUGHT (`sorryAx`) |
| T2 | Live negative tamper: delete `coeff_mul_pair_cancel` | `Link3_SymMatrixTraceBias.lean` | CAUGHT (`rc = 1`, `49.16s`) |

## Limitations & Disclosure

See [`LIMITATIONS.md`](LIMITATIONS.md), [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`SECURITY.md`](SECURITY.md) for complete scope boundaries, falsification criteria, AI-assistance disclosure, and coordinated private disclosure status for the embargoed upstream `tools/lint.py` finding.
