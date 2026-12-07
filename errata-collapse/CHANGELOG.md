<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog

All notable changes to `lts-errata-collapse-suite` are documented here. Versioning follows Semantic Versioning 2.0.0 with `VERSION` as the single source of truth.

## [1.0.0] - 2026-12-06

### Added
- Cryptographically hashed forensic census of `lefttosolve2/open-math-agents` commit `c9fb3b6d83a4` and live `wiki.lefttosolve.com` API snapshots (`data/lts_corpus_census.json`, `data/errata_e1_e7_manifest.json`, `data/MANIFEST.sha256`).
- Zero-Mathlib Lean 4.35.0 formal proof library (`lean/LTSErrataCollapse/`): machine-checked Errata E1--E6, compound-class `letI` shadowing reproduction, constructive Ehrenfeucht--Fraisse back-and-forth game (`EhrenfeuchtFraisse.lean`), executable normal-form compiler `compileToUnordered`, and full positive Order-Invariant FO Collapse Theorem for treewidth `k = 0` (`ThresholdNormalForm.lean`).
- Palomar-compliant `Challenge.lean`, `Solution.lean`, `comparator.json`, `VerifyAxioms.lean`, `NonVacuity.lean`, and `AdversarialTests.lean`, verified across all 6 bundled Lean 4.35.0 kernels.
- Five independent computational differential oracles: Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17.0, ISO C11 linked with hand-written x86-64 NASM assembly (Win64 + SysV64), C++20 exhaustive minimax EF game solver, and Python reference oracle with Hypothesis property tests and 100% mutation kill rate.
- Zero-warning 9-page AMS-LaTeX preprint (`paper/main.tex`, `dist/Donahue_2026_lts_errata_collapse.pdf`, clean-room `dist/arxiv_submission.tar.gz`).
- Collegial public outreach drafts (`outreach/github_issues/E1..E7.md`, `outreach/emails/MAINTAINER_AND_AUTHOR_OUTREACH.md`) and strictly gitignored private security advisory (`PRIVATE_SECURITY_ADVISORY/`).
