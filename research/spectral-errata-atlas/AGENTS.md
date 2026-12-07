<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# AGENTS.md — Canonical Agent Instructions (`lts-spectral-errata-atlas`)

## Purpose
This repository (`lts-spectral-errata-atlas`, v1.0.0) delivers:
1. A commit-pinned three-site forensic errata audit of `lefttosolve.com`, `wiki.lefttosolve.com`, and `github.com/lefttosolve2/open-math-agents` (commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06) covering all `110,151` Lean files and `3,099` `open_review.json` entries (`data/lts_forensic_census_c9fb3b6d.json`).
2. Six linked zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formal modules (`lean/LtsSpectralAtlas/`) exposing audited defects and completely solving the underlying non-degenerate mathematics (`MO-107437`, `MO-237999`, `MO-298064`, `MO-331165`, `MO-217457`, plus six-state lexer soundness), with `90` public theorems (`68` library + `22` Palomar signature-matched targets) independently verified across **six Lean kernels** (`lean 4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus dual live negative tamper checks.
3. Nine independent polyglot verification engines (Safe Rust `#![forbid(unsafe_code)]`, Zig 0.17, ISO C11 + Win64 ABI x86-64 NASM Assembly, ISO C++20, Exact Python `Fraction`, Eshkol AOT native compiler, Tsotchke Moonlab WASM, Tsotchke QGTL C11, and Tsotchke QRNG deterministic 64-bit mixer) achieving five-way bit-exact FNV-1a64 parity (`70b782493fb2c2c6`) across `231,592` finite-field symmetric matrices and `4,096` four-vertex digraphs.
4. A publication-grade AMS-LaTeX white paper (`paper/main.tex` -> `dist/Donahue_2026_lts_spectral_errata_atlas.pdf`, `0.00 pt` overfull/underfull hboxes, clean-room verified `dist/arxiv_submission.tar.gz`) and constructive upstream outreach (`outreach/`).

## Build Standard v1.2.0 Hard Rules (`R1`–`R8`)
- **R1–R3:** Zero commit/push friction. Commit directly to `main`. No branch protection, no commit/tag GPG/SSH signing, no git hooks, no blocking CI gates; `.github/workflows/verify.yml` is strictly informational (`continue-on-error` / non-blocking).
- **R4:** No Dependabot/Renovate, no PR templates, no Copilot instructions, no CodeRabbit, no FUNDING.
- **R5–R6:** Never fabricate metrics, counts, citations, axiom outputs, or test passes. Every number must come from an executed command on the current repository tree.
- **R7:** Classify every audit finding as exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- **R8:** Precedence: Owner instruction -> `R1`–`R8` -> Build Standard v1.2.0 / Playbook v1.3 -> ecosystem conventions.

## Author, Legal Hygiene, and Security Embargo
- **Author / Copyright Holder:** `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
- **Legal Hygiene:** Never assert `"unformed LLC entity"` as a legal affiliation or copyright holder; use `0thernes` strictly as the research lab / GitHub handle (`https://github.com/0thernes`, `https://0thernes.art`).
- **Dual License:** Code under `Apache-2.0` (`LICENSE`); manuscripts, PDFs, outreach, datasets, and docs under `CC-BY-4.0` (`LICENSE-DOCS`).
- **Private Disclosure Embargo:** Never commit any concrete pre-compile exploit string targeting upstream `tools/lint.py` into this public repository. Enforced automatically by `tests/test_all.py::test_no_embargoed_live_exploit_committed_in_public_repo`.

## One-Word Commands (`justfile`)
- `just reproduce` — Full clean-clone verification pipeline (`lean`, `oracles`, `test`, `paper`, `audit`).
- `just lean` — Build Lean 4.35.0 library, audit `VerifyAxioms.lean`, run all 6 Lean kernels + dual tamper checks.
- `just oracles` — Compile & run all 9 polyglot engines and assert 5-way bit-exact FNV-1a64 parity (`70b782493fb2c2c6`).
- `just test` — Run `pytest` falsifiable, negative, Hypothesis property, differential, and mutation test suite.
- `just paper` — Regenerate figures and compile `paper/main.tex` with Tectonic (asserting 0 TeX warnings).
- `just audit` — Run `scripts/check_readme_axioms.py` and `scripts/Audit-Repo.ps1`.

## Invariants
- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, `@[implemented_by]`, or custom `axiom` in any Lean proof module (`lean/PalomarChallenge.lean` contains intentional `sorry` challenge stubs only and is excluded from default targets).
- `lean/VerifyAxioms.lean` must report zero forbidden axioms and zero `Classical.choice` across all 38 audited declarations (`results/lean_axioms_verbatim.txt`), matching the verbatim block in `README.md`.
- Epistemic boundaries must never be blurred: Lean theorems (Layer 1), exact native/Eshkol oracles (Layer 2), IEEE-754 `numerical_approximation` Moonlab/QGTL & classical deterministic QRNG-mixer checks (Layer 3), and pinned forensic audit (Layer 4).
