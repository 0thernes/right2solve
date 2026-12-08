<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Repository Index & Table of Contents (`INDEX.md`)

Auto-generated deterministic index of `177` source, proof, evidence, receipt, paper, outreach, and documentation files in `lts-formal-errata-frontier`.

## Top-Level Directory Map

| Section | Files | Purpose |
| :--- | ---: | :--- |
| `(root)` | 39 | Build Standard manifests, legal licenses, agent entrypoints, claims/limitations ledgers, and verification indexes |
| `.cursor` | 1 | Cursor IDE project rules matching Build Standard v1.2.0 |
| `.github` | 7 | Informational CI, release attestation, Pages deployment, R7 labels, and structured issue templates |
| `.hypothesis` | 6 | Project files |
| `asm` | 1 | Hand-written x86-64 GAS assembly kernels (`gcd_u64_asm`, `orient2d_i64_asm`) |
| `c` | 3 | ISO C11 verification engine, LLVM libFuzzer harness, and CBMC bounded model checking harness |
| `cpp` | 1 | C++20 Order-Invariant FO model checker, cyclotomic verifier, and Cauchy-Schwarz purity checker |
| `data` | 23 | Commit-pinned SHA-256 Left to Solve evidence corpus (`errata_corpus.json`, 20 verbatim Apache-2.0 fixtures, `MANIFEST.sha256`) |
| `docs` | 22 | Architecture, ADRs, verification methodology, threat model, run log, preregistration, reviews, static Pages site, and social media card |
| `eshkol` | 1 | Native Eshkol exact integer verification script (`errata_verify.esk`) |
| `examples` | 1 | Standalone offline quickstart verification demo |
| `lean` | 22 | 7-link zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formal suite, Palomar/Comparator targets, and axiom auditor |
| `outreach` | 10 | Collegial, commit-pinned GitHub issue drafts, email template, and dry-run-default dispatcher |
| `paper` | 10 | AMS-LaTeX monograph (`main.tex`), Crossref-verified `references.bib`, and 4 Okabe-Ito vector figures |
| `reference` | 1 | Exact zero-float Python reference oracle (`naive_oracle.py`) |
| `results` | 7 | Frozen verification receipts (6-kernel report, Lean axioms, 6-language polyglot, Moonlab, QGTL, 64-batch QRNG, Crossref citations) |
| `rust` | 3 | Safe Rust (`#![forbid(unsafe_code)]`) Lean 4 lexer/scanner, FIPS 180-4 SHA-256, and mathematical oracle |
| `scripts` | 14 | Six-kernel verifier, polyglot collector, upstream LTS lint patch, quantum stack runner, figure/citation/hardening scripts, Build Standard auditor |
| `spec` | 1 | TLA+ design model (`PolarityAndLint.tla`) for polarity isolation and AST lint soundness |
| `stack` | 2 | Live C11 integration harnesses for Tsotchke QGTL and paired QRNG vs `xorshift64*` experiment |
| `tests` | 1 | Pytest verification, Hypothesis property-based, negative, and mutation test suite |
| `zig` | 1 | Zig 0.17.1 exhaustive Order-Invariant FO, Manin, and Hesse SIC-POVM verifier |

## Complete File Listing

### `(root)`

- [`.editorconfig`](.editorconfig) (313 B)
- [`.env.example`](.env.example) (401 B)
- [`.gitattributes`](.gitattributes) (509 B)
- [`.gitignore`](.gitignore) (833 B)
- [`.zenodo.json`](.zenodo.json) (1,433 B)
- [`AGENTS.md`](AGENTS.md) (4,404 B)
- [`CHANGELOG.md`](CHANGELOG.md) (2,971 B)
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) (4,209 B)
- [`CITATION.cff`](CITATION.cff) (912 B)
- [`CLAIMS.md`](CLAIMS.md) (6,363 B)
- [`CLAUDE.md`](CLAUDE.md) (11 B)
- [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) (866 B)
- [`CONTRIBUTING.md`](CONTRIBUTING.md) (1,330 B)
- [`DEVIATIONS.md`](DEVIATIONS.md) (1,558 B)
- [`ERRATA.md`](ERRATA.md) (2,645 B)
- [`FALSIFIABILITY.md`](FALSIFIABILITY.md) (1,820 B)
- [`formalization.yaml`](formalization.yaml) (3,339 B)
- [`GEMINI.md`](GEMINI.md) (13 B)
- [`HARDENING_LOG.md`](HARDENING_LOG.md) (1,218 B)
- [`INDEX.md`](INDEX.md) (16,363 B)
- [`justfile`](justfile) (1,765 B)
- [`LICENSE`](LICENSE) (11,355 B)
- [`LICENSE-DOCS`](LICENSE-DOCS) (751 B)
- [`LIMITATIONS.md`](LIMITATIONS.md) (3,411 B)
- [`LINK_STATUS.tsv`](LINK_STATUS.tsv) (13,717 B)
- [`llms-full.txt`](llms-full.txt) (4,620 B)
- [`llms.txt`](llms.txt) (1,863 B)
- [`MANIFEST.sha256`](MANIFEST.sha256) (18,373 B)
- [`pyproject.toml`](pyproject.toml) (530 B)
- [`README.md`](README.md) (6,678 B)
- [`REPLICATION.md`](REPLICATION.md) (1,954 B)
- [`repo-standard.schema.json`](repo-standard.schema.json) (5,417 B)
- [`repo.yaml`](repo.yaml) (8,717 B)
- [`ROADMAP.md`](ROADMAP.md) (1,053 B)
- [`SECURITY.md`](SECURITY.md) (1,141 B)
- [`SUPPORT.md`](SUPPORT.md) (416 B)
- [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) (1,572 B)
- [`UPGRADING.md`](UPGRADING.md) (989 B)
- [`VERSION`](VERSION) (7 B)

### `.cursor`

- [`.cursor/rules/build-standard.mdc`](.cursor/rules/build-standard.mdc) (323 B)

### `.github`

- [`.github/ISSUE_TEMPLATE/bug_report.yml`](.github/ISSUE_TEMPLATE/bug_report.yml) (1,515 B)
- [`.github/ISSUE_TEMPLATE/config.yml`](.github/ISSUE_TEMPLATE/config.yml) (475 B)
- [`.github/ISSUE_TEMPLATE/erratum_report.yml`](.github/ISSUE_TEMPLATE/erratum_report.yml) (1,581 B)
- [`.github/labels.tsv`](.github/labels.tsv) (1,165 B)
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) (4,080 B)
- [`.github/workflows/pages.yml`](.github/workflows/pages.yml) (969 B)
- [`.github/workflows/release.yml`](.github/workflows/release.yml) (1,624 B)

### `.hypothesis`

- [`.hypothesis/constants/13030a8566e3a00e`](.hypothesis/constants/13030a8566e3a00e) (698 B)
- [`.hypothesis/constants/799cf2735f2f6f21`](.hypothesis/constants/799cf2735f2f6f21) (713 B)
- [`.hypothesis/constants/985672bf97982c96`](.hypothesis/constants/985672bf97982c96) (698 B)
- [`.hypothesis/constants/b158768363de8a5b`](.hypothesis/constants/b158768363de8a5b) (669 B)
- [`.hypothesis/constants/d8ec7bdcab975416`](.hypothesis/constants/d8ec7bdcab975416) (458 B)
- [`.hypothesis/constants/e82a91e0c63093f0`](.hypothesis/constants/e82a91e0c63093f0) (669 B)

### `asm`

- [`asm/errata_kernels.S`](asm/errata_kernels.S) (2,219 B)

### `c`

- [`c/cbmc_errata.c`](c/cbmc_errata.c) (2,503 B)
- [`c/errata_engine.c`](c/errata_engine.c) (6,661 B)
- [`c/fuzz_errata.c`](c/fuzz_errata.c) (2,223 B)

### `cpp`

- [`cpp/fo_model_checker.cpp`](cpp/fo_model_checker.cpp) (5,874 B)

### `data`

- [`data/lts_evidence/errata_corpus.json`](data/lts_evidence/errata_corpus.json) (23,584 B)
- [`data/lts_evidence/fixtures/E1_proof.lean`](data/lts_evidence/fixtures/E1_proof.lean) (5,684 B)
- [`data/lts_evidence/fixtures/E1_stmt.lean`](data/lts_evidence/fixtures/E1_stmt.lean) (3,122 B)
- [`data/lts_evidence/fixtures/E2_proof.lean`](data/lts_evidence/fixtures/E2_proof.lean) (229 B)
- [`data/lts_evidence/fixtures/E2_stmt.lean`](data/lts_evidence/fixtures/E2_stmt.lean) (3,295 B)
- [`data/lts_evidence/fixtures/E3_proof.lean`](data/lts_evidence/fixtures/E3_proof.lean) (311 B)
- [`data/lts_evidence/fixtures/E3_stmt.lean`](data/lts_evidence/fixtures/E3_stmt.lean) (2,681 B)
- [`data/lts_evidence/fixtures/E4_proof.lean`](data/lts_evidence/fixtures/E4_proof.lean) (5,894 B)
- [`data/lts_evidence/fixtures/E4_stmt.lean`](data/lts_evidence/fixtures/E4_stmt.lean) (4,867 B)
- [`data/lts_evidence/fixtures/E5_proof.lean`](data/lts_evidence/fixtures/E5_proof.lean) (4,765 B)
- [`data/lts_evidence/fixtures/E5_stmt.lean`](data/lts_evidence/fixtures/E5_stmt.lean) (7,327 B)
- [`data/lts_evidence/fixtures/E6_proof.lean`](data/lts_evidence/fixtures/E6_proof.lean) (2,517 B)
- [`data/lts_evidence/fixtures/E6_stmt.lean`](data/lts_evidence/fixtures/E6_stmt.lean) (6,439 B)
- [`data/lts_evidence/fixtures/E7_abc.lean`](data/lts_evidence/fixtures/E7_abc.lean) (1,690 B)
- [`data/lts_evidence/fixtures/E7_bsd.lean`](data/lts_evidence/fixtures/E7_bsd.lean) (1,800 B)
- [`data/lts_evidence/fixtures/E7_gb.lean`](data/lts_evidence/fixtures/E7_gb.lean) (1,808 B)
- [`data/lts_evidence/fixtures/E7_ns.lean`](data/lts_evidence/fixtures/E7_ns.lean) (3,697 B)
- [`data/lts_evidence/fixtures/E7_pnp.lean`](data/lts_evidence/fixtures/E7_pnp.lean) (1,463 B)
- [`data/lts_evidence/fixtures/E7_rh.lean`](data/lts_evidence/fixtures/E7_rh.lean) (1,179 B)
- [`data/lts_evidence/fixtures/E7_ym.lean`](data/lts_evidence/fixtures/E7_ym.lean) (2,224 B)
- [`data/lts_evidence/fixtures/E8_komlos.lean`](data/lts_evidence/fixtures/E8_komlos.lean) (2,874 B)
- [`data/lts_evidence/whole_corpus_census.json`](data/lts_evidence/whole_corpus_census.json) (8,063 B)
- [`data/MANIFEST.sha256`](data/MANIFEST.sha256) (2,241 B)

### `docs`

- [`docs/adr/0001-zero-mathlib-zero-choice-six-kernels.md`](docs/adr/0001-zero-mathlib-zero-choice-six-kernels.md) (1,078 B)
- [`docs/adr/0002-epistemic-layer-isolation.md`](docs/adr/0002-epistemic-layer-isolation.md) (965 B)
- [`docs/ai.md`](docs/ai.md) (1,127 B)
- [`docs/architecture.md`](docs/architecture.md) (1,775 B)
- [`docs/faq.md`](docs/faq.md) (1,489 B)
- [`docs/glossary.md`](docs/glossary.md) (2,097 B)
- [`docs/LITERATURE_SEARCH_LOG.md`](docs/LITERATURE_SEARCH_LOG.md) (2,402 B)
- [`docs/media/social-preview.png`](docs/media/social-preview.png) (116,416 B)
- [`docs/operations.md`](docs/operations.md) (1,259 B)
- [`docs/preregistration.md`](docs/preregistration.md) (2,565 B)
- [`docs/reviews/cycle1_report.json`](docs/reviews/cycle1_report.json) (7,031 B)
- [`docs/reviews/cycle2_report.json`](docs/reviews/cycle2_report.json) (1,432 B)
- [`docs/reviews/cycle3_report.json`](docs/reviews/cycle3_report.json) (501 B)
- [`docs/reviews/HARDENING_CYCLE_1.md`](docs/reviews/HARDENING_CYCLE_1.md) (4,428 B)
- [`docs/reviews/HARDENING_CYCLE_2.md`](docs/reviews/HARDENING_CYCLE_2.md) (1,530 B)
- [`docs/reviews/HARDENING_CYCLE_3.md`](docs/reviews/HARDENING_CYCLE_3.md) (950 B)
- [`docs/reviews/red-team-audit.md`](docs/reviews/red-team-audit.md) (2,274 B)
- [`docs/reviews/TEN_PASS_REVIEW.md`](docs/reviews/TEN_PASS_REVIEW.md) (3,217 B)
- [`docs/run-log.md`](docs/run-log.md) (2,336 B)
- [`docs/site/index.html`](docs/site/index.html) (9,461 B)
- [`docs/threat-model.md`](docs/threat-model.md) (1,806 B)
- [`docs/verification.md`](docs/verification.md) (2,626 B)

### `eshkol`

- [`eshkol/errata_verify.esk`](eshkol/errata_verify.esk) (7,345 B)

### `examples`

- [`examples/quickstart_verify.py`](examples/quickstart_verify.py) (4,751 B)

### `lean`

- [`lean/Challenge.lean`](lean/Challenge.lean) (3,107 B)
- [`lean/comparator.json`](lean/comparator.json) (675 B)
- [`lean/lake-manifest.json`](lean/lake-manifest.json) (126 B)
- [`lean/lakefile.toml`](lean/lakefile.toml) (462 B)
- [`lean/lean-toolchain`](lean/lean-toolchain) (25 B)
- [`lean/LTSFormalErrata/AdversarialTests.lean`](lean/LTSFormalErrata/AdversarialTests.lean) (4,478 B)
- [`lean/LTSFormalErrata/BostTopologyRepair.lean`](lean/LTSFormalErrata/BostTopologyRepair.lean) (13,455 B)
- [`lean/LTSFormalErrata/DiophantineAndArithmeticFrontier.lean`](lean/LTSFormalErrata/DiophantineAndArithmeticFrontier.lean) (10,329 B)
- [`lean/LTSFormalErrata/HolyhedronRepair.lean`](lean/LTSFormalErrata/HolyhedronRepair.lean) (10,723 B)
- [`lean/LTSFormalErrata/LeanSyntaxHazardsRepair.lean`](lean/LTSFormalErrata/LeanSyntaxHazardsRepair.lean) (7,808 B)
- [`lean/LTSFormalErrata/LintAndPlaceholderSoundness.lean`](lean/LTSFormalErrata/LintAndPlaceholderSoundness.lean) (10,888 B)
- [`lean/LTSFormalErrata/ManinRepair.lean`](lean/LTSFormalErrata/ManinRepair.lean) (32,357 B)
- [`lean/LTSFormalErrata/NonVacuity.lean`](lean/LTSFormalErrata/NonVacuity.lean) (4,996 B)
- [`lean/LTSFormalErrata/OrderInvariantRepair.lean`](lean/LTSFormalErrata/OrderInvariantRepair.lean) (91,633 B)
- [`lean/LTSFormalErrata/PolarityCollapse.lean`](lean/LTSFormalErrata/PolarityCollapse.lean) (14,443 B)
- [`lean/LTSFormalErrata/QuantumAuditBridge.lean`](lean/LTSFormalErrata/QuantumAuditBridge.lean) (12,659 B)
- [`lean/LTSFormalErrata.lean`](lean/LTSFormalErrata.lean) (643 B)
- [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) (3,954 B)
- [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean) (4,791 B)
- [`lean/Solution.lean`](lean/Solution.lean) (3,704 B)
- [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) (6,221 B)
- [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) (8,313 B)

### `outreach`

- [`outreach/CHECKER_E7_E8_1311_inline_mp_and_placeholders.md`](outreach/CHECKER_E7_E8_1311_inline_mp_and_placeholders.md) (4,564 B)
- [`outreach/dispatch_gh_issues.ps1`](outreach/dispatch_gh_issues.ps1) (2,537 B)
- [`outreach/EMAIL_Guillaume_Baud_LTS_Maintainers.txt`](outreach/EMAIL_Guillaume_Baud_LTS_Maintainers.txt) (2,690 B)
- [`outreach/ISSUE_E1_order_invariant_queries.md`](outreach/ISSUE_E1_order_invariant_queries.md) (2,403 B)
- [`outreach/ISSUE_E2_E3_polarity_collapse.md`](outreach/ISSUE_E2_E3_polarity_collapse.md) (2,648 B)
- [`outreach/ISSUE_E4_E5_E6_statement_repairs.md`](outreach/ISSUE_E4_E5_E6_statement_repairs.md) (2,933 B)
- [`outreach/ISSUE_E7_E8_lint_and_placeholders.md`](outreach/ISSUE_E7_E8_lint_and_placeholders.md) (3,137 B)
- [`outreach/ISSUE_E9_KoaOkano_oeis_errata.md`](outreach/ISSUE_E9_KoaOkano_oeis_errata.md) (1,060 B)
- [`outreach/LTS_LIVE_ISSUE_DEDUP_MAP.md`](outreach/LTS_LIVE_ISSUE_DEDUP_MAP.md) (3,545 B)
- [`outreach/README.md`](outreach/README.md) (2,205 B)

### `paper`

- [`paper/figures/fig1_errata_taxonomy.pdf`](paper/figures/fig1_errata_taxonomy.pdf) (41,231 B)
- [`paper/figures/fig1_errata_taxonomy.png`](paper/figures/fig1_errata_taxonomy.png) (267,321 B)
- [`paper/figures/fig2_manin_and_holyhedron.pdf`](paper/figures/fig2_manin_and_holyhedron.pdf) (58,589 B)
- [`paper/figures/fig2_manin_and_holyhedron.png`](paper/figures/fig2_manin_and_holyhedron.png) (231,552 B)
- [`paper/figures/fig3_six_kernel_polyglot.pdf`](paper/figures/fig3_six_kernel_polyglot.pdf) (39,598 B)
- [`paper/figures/fig3_six_kernel_polyglot.png`](paper/figures/fig3_six_kernel_polyglot.png) (275,078 B)
- [`paper/figures/fig4_quantum_sic_and_qrng.pdf`](paper/figures/fig4_quantum_sic_and_qrng.pdf) (53,628 B)
- [`paper/figures/fig4_quantum_sic_and_qrng.png`](paper/figures/fig4_quantum_sic_and_qrng.png) (194,577 B)
- [`paper/main.tex`](paper/main.tex) (38,050 B)
- [`paper/references.bib`](paper/references.bib) (4,304 B)

### `reference`

- [`reference/naive_oracle.py`](reference/naive_oracle.py) (7,636 B)

### `results`

- [`results/citation_verification.json`](results/citation_verification.json) (4,454 B)
- [`results/lean_axioms.txt`](results/lean_axioms.txt) (9,288 B)
- [`results/moonlab_receipt.json`](results/moonlab_receipt.json) (1,259 B)
- [`results/polyglot_receipts.json`](results/polyglot_receipts.json) (16,251 B)
- [`results/qgtl_receipt.json`](results/qgtl_receipt.json) (561 B)
- [`results/qrng_statistical_report.json`](results/qrng_statistical_report.json) (2,684 B)
- [`results/six_kernel_report.json`](results/six_kernel_report.json) (1,085 B)

### `rust`

- [`rust/Cargo.lock`](rust/Cargo.lock) (163 B)
- [`rust/Cargo.toml`](rust/Cargo.toml) (412 B)
- [`rust/src/main.rs`](rust/src/main.rs) (21,059 B)

### `scripts`

- [`scripts/audit-checks.tsv`](scripts/audit-checks.tsv) (8,384 B)
- [`scripts/Audit-Repo.ps1`](scripts/Audit-Repo.ps1) (17,146 B)
- [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py) (1,707 B)
- [`scripts/collect_polyglot_receipts.py`](scripts/collect_polyglot_receipts.py) (9,900 B)
- [`scripts/export_i_drive_packs.py`](scripts/export_i_drive_packs.py) (5,177 B)
- [`scripts/freeze_release.py`](scripts/freeze_release.py) (5,771 B)
- [`scripts/generate_figures.py`](scripts/generate_figures.py) (14,601 B)
- [`scripts/harden_3x1000.py`](scripts/harden_3x1000.py) (57,562 B)
- [`scripts/lts_lint_patch.py`](scripts/lts_lint_patch.py) (11,064 B)
- [`scripts/replay_moonlab_wasm.mjs`](scripts/replay_moonlab_wasm.mjs) (8,119 B)
- [`scripts/run_quantum_stack.py`](scripts/run_quantum_stack.py) (7,055 B)
- [`scripts/verify_citations.py`](scripts/verify_citations.py) (2,718 B)
- [`scripts/verify_lean_six_kernels.py`](scripts/verify_lean_six_kernels.py) (9,643 B)
- [`scripts/verify_lean_six_kernels.sh`](scripts/verify_lean_six_kernels.sh) (233 B)

### `spec`

- [`spec/PolarityAndLint.tla`](spec/PolarityAndLint.tla) (1,936 B)

### `stack`

- [`stack/errata_qgtl.c`](stack/errata_qgtl.c) (6,100 B)
- [`stack/errata_qrng.c`](stack/errata_qrng.c) (6,685 B)

### `tests`

- [`tests/test_all.py`](tests/test_all.py) (16,958 B)

### `zig`

- [`zig/src/main.zig`](zig/src/main.zig) (7,377 B)
