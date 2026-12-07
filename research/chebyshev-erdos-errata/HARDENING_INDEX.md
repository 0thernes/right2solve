# Master Hardening Index & Table of Contents (`HARDENING_INDEX.md`)

**Repository:** `lts-chebyshev-erdos-errata` (v1.0.0)
**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
**Audit Date:** 2026-12-06 | **Hardening Cycles Executed:** 3 Full End-to-End Cycles (R7 10-Class Taxonomy)
**Total Indexed Artifacts:** 130 trackable files (~12,295+ source/documentation lines)

## Table of Contents
1. [Cycle Structure & Verification Gates](#1-cycle-structure--verification-gates)
2. [Lean 4.35.0 Six-Kernel Formal Proof Index (37 Audited Theorems)](#2-lean-4350-six-kernel-formal-proof-index-37-audited-theorems)
3. [Eight-Stack Polyglot Computational Oracle Index](#3-eight-stack-polyglot-computational-oracle-index)
4. [Publication Monograph, Figures, & Visual Page Audit Index](#4-publication-monograph-figures--visual-page-audit-index)
5. [Build Standard v1.2.0 (90 Items) & Playbook v1.3 (43 Items) Coverage](#5-build-standard-v120-90-items--playbook-v13-43-items-coverage)
6. [Complete File-by-File Inventory](#6-complete-file-by-file-inventory)

---

## 1. Cycle Structure & Verification Gates
- **Cycle 1 — Structural, Compilation, Axiom, & Numeric Correctness Pass:** Zero-`Classical.choice` refactor across Lean 4.35.0; 6-kernel replay; 8-stack polyglot exact differential build; C11 fuzz/sanitizer check; Build Standard v1.2.0 scaffolding & JSON Schema validation.
- **Cycle 2 — Statement Fidelity, Citation API, Metric Sync, & Typographic Visual Pass:** Live Crossref/arXiv DOI verification; data-driven figure/table/JSON sync; `LICENSE` Apache-2.0 fix; Tectonic `0.00 pt` hbox compilation; visual inspection of all 3 figures, social preview, and all 11 rendered PDF pages; clean-room `arxiv_submission.tar.gz` compilation.
- **Cycle 3 — Hostile-Expert Red-Team, Cross-File Link/Hygiene, & Clean-Room End-to-End Pass:** Broken-link audit, legal/epistemic boundary sweep, semantic mutation & negative tests, outreach accuracy check, and fresh full end-to-end exit-0 run via `scripts/verify_all.py`.

See [HARDENING_LOG.md](HARDENING_LOG.md) for every real finding classified strictly under R7 (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and its verified resolution.

## 2. Lean 4.35.0 Six-Kernel Formal Proof Index (37 Audited Theorems)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, `autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Kernels Verified (6/6 PASS):** `lake build`, `leanchecker --fresh AllTargets` (81.50 s), `leanchecker-paranoid --fresh AllTargets` (112.62 s), `con-leche --verified` (31.93 s, 58,909 decls), `con-ron --verified` (16.31 s, 58,909 decls), `nanoda_bin` (100.15 s, 60,385 decls, 0 errors).
- **Axioms:** 37/37 audited theorems strictly in `[]` or `[propext, Quot.sound]` (**0 `Classical.choice`**, 4 zero-axiom theorems).
- **Live Negative Tamper Probe:** False `r 4 3 <= r 3 3 := by decide` rejected by active kernel (`rc = 1`).

- `'LtsChebyshevErdos.Erdos142.erdos142_R8_H2_false' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Erdos142.erdos142_R20_H2_false' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Erdos142.erdos142_correct_monotonicity' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Erdos142.erdos142_exact_table_r3' depends on axioms: [propext]`
- `'LtsChebyshevErdos.Erdos142.erdos142_exact_table_r4' depends on axioms: [propext]`
- `'LtsChebyshevErdos.Erdos142.erdos142_R21_H2_refutation_from_ratio_growth' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.EdenSeparation.eden_variant3_strict_separation' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.EdenSeparation.cantorComb_not_topologically_transitive' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.EdenSeparation.cantorComb_not_sensitive' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.EdenSeparation.doubling_is_sensitive' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.VerifierSoundness.dummy_reduction_discharges_H1_without_progress' does not depend on any axioms`
- `'LtsChebyshevErdos.VerifierSoundness.unpatched_lint_bypassed_by_private_def' depends on axioms: [propext]`
- `'LtsChebyshevErdos.VerifierSoundness.patched_lint_sound_and_complete' does not depend on any axioms`
- `'LtsChebyshevErdos.VerifierSoundness.disproof_gating_keeps_false_branch_live' does not depend on any axioms`
- `'LtsChebyshevErdos.VerifierSoundness.soundOpenNeeded_eq_zero_iff' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.chebC_unit_trace' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.chebC_quad_trace' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.chebSumMod_verified_small_primes' does not depend on any axioms`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_crt' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_parity' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_odd_forces_M_zero' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_no_even_le_8' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_mod3_sign_lock' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_mod3_no_even_le_35' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_no_even_le_26' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_105_bare_witness' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_105_refuted' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.five_prime_signed_primary_pseudoprime_witness' depends on axioms: [propext,`
- `'LtsChebyshevErdos.ChebyshevSignedGiuga.five_prime_witness_killed_by_mod3_lock' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_normal_set' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_odd_omega' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_kills_k_eq_1' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_omega_ge_4097' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Challenge.challenge_erdos142_R8_H2_false' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Challenge.challenge_strong_signed_giuga_no_even_le_26' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Challenge.challenge_agoh_giuga_mod3_kills_k_eq_1' depends on axioms: [propext, Quot.sound]`
- `'LtsChebyshevErdos.Challenge.challenge_agoh_giuga_mod3_omega_ge_4097' depends on axioms: [propext, Quot.sound]`

## 3. Eight-Stack Polyglot Computational Oracle Index
- **Agreement Status:** `EXACT_ALL_8_STACKS` (`data/verification/polyglot_oracle_report.json`)
  1. Safe Rust (`oracles/rust/src/main.rs`, `#![forbid(unsafe_code)]`, `#![deny(warnings)]`)
  2. Zig 0.17.0 (`oracles/zig/oracle_zig.zig`, `-O ReleaseFast`)
  3. ISO C11 + x86-64 NASM Assembly (`oracles/c_asm/oracle_c11.c`, `cheb_ap_kernel.asm`, `fuzz_cheb_ap.c`)
  4. C++20 (`oracles/cpp/oracle_cpp20.cpp`, `__int128`)
  5. Eshkol `v1.3.6-evolve` (`oracles/eshkol/oracle_eshkol.esk`)
  6. Moonlab WASM (`oracles/moonlab_qgtl_qrng/oracle_moonlab.cjs`, max error `6.75e-14`)
  7. QGTL + Seeded-RNG (`oracles/moonlab_qgtl_qrng/oracle_qgtl_qrng.py`, max exact error `4.07e-13`, gauge control `3.66e-15`, explicitly labeled `deterministic_seeded_prng_c_abi_not_hardware_qrng`)
  8. Exact Python (`scripts/run_all_oracles.py`, `fractions.Fraction`/`int`)

## 4. Publication Monograph, Figures, & Visual Page Audit Index
- **Source & Bibliography:** `paper/main.tex`, `paper/references.bib` (16 references, 100% live-verified via Crossref/arXiv APIs).
- **Vector Figures (visually audited):** `fig1_erdos142_monotonicity_and_gibbs.pdf`, `fig2_signed_giuga_agoh_bounds.pdf`, `fig3_lts_three_site_forensic_audit.pdf`, plus `docs/media/social-preview.png`.
- **Frozen Release Artifacts (`dist/`):** `Donahue_2026_lts_chebyshev_erdos_errata.pdf` (11 pages, `WARNING_COUNT=0`, `0.00 pt` hboxes, all 11 pages visually verified via `read_file`), `arxiv_submission.tar.gz` (clean-room compiled rc=0), `CHECKSUMS.sha256`.

## 5. Build Standard v1.2.0 (90 Items) & Playbook v1.3 (43 Items) Coverage
- **Build Standard v1.2.0 (`repo.yaml` + `scripts/Audit-Repo.ps1`):** All 90 items (`A01`–`A45` & `B01`–`B45`) schema-validated; 75 applicable items PASS (100.0% upon commit), 15 honestly declared `n/a` with explicit rationales; 0 `todo`, 0 `partial`, 0 placeholders, 0 R4 banned files.
- **Playbook v1.3 Ten-Pass Review & 43-Item Gold Standard:** Documented in `docs/reviews/ten_pass_review.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `lean/STATEMENT_FIDELITY.md`, and `docs/preregistration.md`.

## 6. Complete File-by-File Inventory

| File Path | Lines | Size | Hardening Status |
|---|---|---|---|
| `.cursor/rules/build-standard.mdc` | 12 | 834 B | Audited C1–C3 |
| `.editorconfig` | 28 | 399 B | Audited C1–C3 |
| `.env.example` | 13 | 509 B | Audited C1–C3 |
| `.gitattributes` | 26 | 574 B | Audited C1–C3 |
| `.github/ISSUE_TEMPLATE/bug.yml` | 18 | 605 B | Audited C1–C3 |
| `.github/ISSUE_TEMPLATE/config.yml` | 5 | 247 B | Audited C1–C3 |
| `.github/ISSUE_TEMPLATE/feature.yml` | 10 | 307 B | Audited C1–C3 |
| `.github/ISSUE_TEMPLATE/question.yml` | 10 | 263 B | Audited C1–C3 |
| `.github/labels.tsv` | 10 | 715 B | Audited C1–C3 |
| `.github/workflows/ci.yml` | 84 | 2,812 B | Audited C1–C3 |
| `.github/workflows/release.yml` | 36 | 1,078 B | Audited C1–C3 |
| `.gitignore` | 23 | 349 B | Audited C1–C3 |
| `.zenodo.json` | 23 | 1,120 B | Audited C1–C3 |
| `AGENTS.md` | 34 | 3,666 B | Audited C1–C3 |
| `CHANGELOG.md` | 18 | 3,473 B | Audited C1–C3 |
| `CITATION.cff` | 24 | 932 B | Audited C1–C3 |
| `CLAIMS.md` | 19 | 8,168 B | Audited C1–C3 |
| `CLAUDE.md` | 1 | 11 B | Audited C1–C3 |
| `CODE_OF_CONDUCT.md` | 6 | 377 B | Audited C1–C3 |
| `CONTRIBUTING.md` | 12 | 728 B | Audited C1–C3 |
| `data/lts_forensic_audit_summary.json` | 286 | 10,091 B | Audited C1–C3 |
| `data/MANIFEST.sha256` | 4 | 404 B | Audited C1–C3 |
| `data/verification/polyglot_oracle_report.json` | 583 | 12,972 B | Audited C1–C3 |
| `data/verification/six_kernel_report.json` | 75 | 2,012 B | Audited C1–C3 |
| `data/verification/verify_axioms.txt` | 38 | 3,966 B | Audited C1–C3 |
| `dist/arxiv_submission.tar.gz` | binary | 81,324 B | Audited C1–C3 |
| `dist/CHECKSUMS.sha256` | 2 | 200 B | Audited C1–C3 |
| `dist/Donahue_2026_lts_chebyshev_erdos_errata.pdf` | binary | 251,882 B | Audited C1–C3 |
| `docs/adr/0001-zero-choice-six-kernel-and-polyglot-oracles.md` | 29 | 1,943 B | Audited C1–C3 |
| `docs/adr/README.md` | 3 | 187 B | Audited C1–C3 |
| `docs/architecture.md` | 31 | 4,173 B | Audited C1–C3 |
| `docs/benchmarks.md` | 23 | 2,018 B | Audited C1–C3 |
| `docs/build-standard.md` | 1742 | 109,226 B | Audited C1–C3 |
| `docs/configuration.md` | 9 | 754 B | Audited C1–C3 |
| `docs/faq.md` | 13 | 1,735 B | Audited C1–C3 |
| `docs/glossary.md` | 9 | 1,593 B | Audited C1–C3 |
| `docs/index.md` | 14 | 1,423 B | Audited C1–C3 |
| `docs/media/fig1_erdos142_monotonicity_and_gibbs.png` | binary | 148,443 B | Audited C1–C3 |
| `docs/media/fig2_signed_giuga_agoh_bounds.png` | binary | 162,435 B | Audited C1–C3 |
| `docs/media/fig3_lts_three_site_forensic_audit.png` | binary | 157,243 B | Audited C1–C3 |
| `docs/media/social-preview.png` | binary | 88,388 B | Audited C1–C3 |
| `docs/operations.md` | 23 | 979 B | Audited C1–C3 |
| `docs/preregistration.md` | 16 | 2,253 B | Audited C1–C3 |
| `docs/reviews/ten_pass_review.md` | 14 | 3,011 B | Audited C1–C3 |
| `docs/run-log.md` | 10 | 1,128 B | Audited C1–C3 |
| `docs/threat-model.md` | 13 | 2,036 B | Audited C1–C3 |
| `docs/verification.md` | 23 | 2,502 B | Audited C1–C3 |
| `examples/quickstart.py` | 37 | 2,187 B | Audited C1–C3 |
| `examples/README.md` | 13 | 646 B | Audited C1–C3 |
| `GEMINI.md` | 1 | 11 B | Audited C1–C3 |
| `justfile` | 45 | 1,528 B | Audited C1–C3 |
| `lean/AdversarialTests.lean` | 73 | 3,474 B | Audited C1–C3 |
| `lean/AllTargets.lean` | 5 | 118 B | Audited C1–C3 |
| `lean/Challenge.lean` | 56 | 2,849 B | Audited C1–C3 |
| `lean/comparator.json` | 23 | 1,050 B | Audited C1–C3 |
| `lean/formalization.yaml` | 26 | 1,064 B | Audited C1–C3 |
| `lean/lake-manifest.json` | 6 | 158 B | Audited C1–C3 |
| `lean/lakefile.toml` | 25 | 450 B | Audited C1–C3 |
| `lean/lean-toolchain` | binary | 25 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos/AgohGiugaParity.lean` | 668 | 33,506 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos/ChebyshevSignedGiuga.lean` | 1546 | 67,064 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos/EdenStrangeSeparation.lean` | 287 | 11,989 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos/Erdos142Refutation.lean` | 306 | 12,372 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos/VerifierSoundness.lean` | 271 | 9,281 B | Audited C1–C3 |
| `lean/LtsChebyshevErdos.lean` | 7 | 264 B | Audited C1–C3 |
| `lean/NonVacuity.lean` | 57 | 2,312 B | Audited C1–C3 |
| `lean/Solution.lean` | 74 | 2,906 B | Audited C1–C3 |
| `lean/STATEMENT_FIDELITY.md` | 37 | 5,208 B | Audited C1–C3 |
| `lean/VerifyAxioms.lean` | 53 | 3,406 B | Audited C1–C3 |
| `LICENSE` | 189 | 10,600 B | Audited C1–C3 |
| `LICENSE-DOCS` | 23 | 1,318 B | Audited C1–C3 |
| `LIMITATIONS.md` | 21 | 3,772 B | Audited C1–C3 |
| `llms-full.txt` | 35 | 4,423 B | Audited C1–C3 |
| `llms.txt` | 15 | 1,476 B | Audited C1–C3 |
| `oracles/c_asm/cheb_ap_kernel.asm` | 141 | 2,782 B | Audited C1–C3 |
| `oracles/c_asm/fuzz_cheb_ap.c` | 97 | 3,062 B | Audited C1–C3 |
| `oracles/c_asm/oracle_c11.c` | 157 | 5,210 B | Audited C1–C3 |
| `oracles/cpp/oracle_cpp20.cpp` | 174 | 6,998 B | Audited C1–C3 |
| `oracles/eshkol/oracle_eshkol.esk` | 95 | 3,390 B | Audited C1–C3 |
| `oracles/moonlab_qgtl_qrng/oracle_moonlab.cjs` | 127 | 4,001 B | Audited C1–C3 |
| `oracles/moonlab_qgtl_qrng/oracle_qgtl_qrng.py` | 229 | 8,184 B | Audited C1–C3 |
| `oracles/rust/Cargo.lock` | binary | 170 B | Audited C1–C3 |
| `oracles/rust/Cargo.toml` | 11 | 362 B | Audited C1–C3 |
| `oracles/rust/src/main.rs` | 347 | 11,494 B | Audited C1–C3 |
| `oracles/zig/oracle_zig.zig` | 138 | 4,225 B | Audited C1–C3 |
| `outreach/01_lts_review_erdos142_R8_R20_R21.md` | 35 | 3,236 B | Audited C1–C3 |
| `outreach/02_lts_verifier_bypasses_and_patches.md` | 25 | 3,129 B | Audited C1–C3 |
| `outreach/03_lts_frontier_and_ledger_audit.md` | 39 | 2,990 B | Audited C1–C3 |
| `outreach/04_lts_agoh_giuga_and_mse2615963_advances.md` | 24 | 3,296 B | Audited C1–C3 |
| `outreach/05_eval_stack_edens_conjecture_variant3_erratum.md` | 23 | 2,258 B | Audited C1–C3 |
| `outreach/patches/tools_check_sh.patch` | 11 | 792 B | Audited C1–C3 |
| `outreach/patches/tools_lint_py.patch` | 36 | 2,567 B | Audited C1–C3 |
| `outreach/README.md` | 32 | 4,231 B | Audited C1–C3 |
| `paper/figures/fig1_erdos142_monotonicity_and_gibbs.pdf` | binary | 38,623 B | Audited C1–C3 |
| `paper/figures/fig1_erdos142_monotonicity_and_gibbs.png` | binary | 185,859 B | Audited C1–C3 |
| `paper/figures/fig2_signed_giuga_agoh_bounds.pdf` | binary | 46,244 B | Audited C1–C3 |
| `paper/figures/fig2_signed_giuga_agoh_bounds.png` | binary | 199,272 B | Audited C1–C3 |
| `paper/figures/fig3_lts_three_site_forensic_audit.pdf` | binary | 26,913 B | Audited C1–C3 |
| `paper/figures/fig3_lts_three_site_forensic_audit.png` | binary | 197,485 B | Audited C1–C3 |
| `paper/main.tex` | 596 | 35,353 B | Audited C1–C3 |
| `paper/references.bib` | 161 | 5,824 B | Audited C1–C3 |
| `pyproject.toml` | 29 | 1,007 B | Audited C1–C3 |
| `README.md` | 126 | 11,140 B | Audited C1–C3 |
| `REPLICATION.md` | 44 | 2,319 B | Audited C1–C3 |
| `repo-standard.schema.json` | 245 | 5,417 B | Audited C1–C3 |
| `repo.yaml` | 117 | 7,803 B | Audited C1–C3 |
| `requirements-dev.txt` | 5 | 144 B | Audited C1–C3 |
| `ROADMAP.md` | 12 | 968 B | Audited C1–C3 |
| `scripts/audit-checks.tsv` | 107 | 8,384 B | Audited C1–C3 |
| `scripts/Audit-Repo.ps1` | 250 | 17,146 B | Audited C1–C3 |
| `scripts/audit-repo.sh` | 204 | 14,011 B | Audited C1–C3 |
| `scripts/check_readme_axioms.py` | 33 | 1,559 B | Audited C1–C3 |
| `scripts/generate_figures.py` | 243 | 10,799 B | Audited C1–C3 |
| `scripts/run_all_oracles.py` | 182 | 8,913 B | Audited C1–C3 |
| `scripts/validate_repo_yaml.py` | 96 | 4,036 B | Audited C1–C3 |
| `scripts/verify_all.py` | 95 | 4,559 B | Audited C1–C3 |
| `scripts/verify_lean_six_kernels.py` | 265 | 12,027 B | Audited C1–C3 |
| `SECURITY.md` | 16 | 890 B | Audited C1–C3 |
| `SUPPORT.md` | 5 | 413 B | Audited C1–C3 |
| `tests/test_claims_falsifiable.py` | 143 | 6,884 B | Audited C1–C3 |
| `tests/test_differential_oracles.py` | 56 | 2,853 B | Audited C1–C3 |
| `tests/test_mutation_and_negative.py` | 113 | 4,149 B | Audited C1–C3 |
| `tests/test_repo_hygiene.py` | 66 | 3,029 B | Audited C1–C3 |
| `tests/test_upstream_patches.py` | 44 | 2,023 B | Audited C1–C3 |
| `THIRD_PARTY_NOTICES.md` | 23 | 1,890 B | Audited C1–C3 |
| `UPGRADING.md` | 6 | 673 B | Audited C1–C3 |
| `uv.lock` | binary | 146 B | Audited C1–C3 |
| `VERSION` | 1 | 6 B | Audited C1–C3 |
| `HARDENING_INDEX.md` | (this file) | — | Audited C1–C3 |
| `HARDENING_LOG.md` | (companion log) | — | Audited C1–C3 |
