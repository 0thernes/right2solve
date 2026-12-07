<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AGENTS.md — Canonical Engineering & Verification Guide

This file is the canonical agent entry point for `lts-errata-collapse-suite` (pointed to by `CLAUDE.md`, `GEMINI.md`, and `.cursor/rules/build-standard.mdc`).

## Project Identity & Legal Hygiene
- **Author & Copyright Holder:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`).
- **Legal Rule:** NEVER assert `"0thernes LLC"` as a legal affiliation or copyright holder. Use `Alexander Stephen Donahue` for copyright/authorship and `0thernes` solely as GitHub handle / personal lab name.
- **Dual License:** Apache-2.0 for code (`LICENSE`), CC-BY-4.0 for manuscripts/docs/data (`LICENSE-DOCS`).

## Hard Rules (Build Standard v1.2.0)
1. **Never gate commits or pushes (R1--R3):** Commit straight to `main`; no branch protection, no commit/tag signing, no git hooks; CI reports only.
2. **Banned files (R4):** Never add Dependabot, Renovate, PR templates, CodeRabbit, `.github/copilot-instructions.md`, or `FUNDING.yml`.
3. **Never fabricate (R6):** Every number, SHA-256 hash, test count, and `#print axioms` block must come from a fresh real run.
4. **10-Class Finding Taxonomy (R7):** Classify every audit finding as exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
5. **Responsible Disclosure Ethics:** `PRIVATE_SECURITY_ADVISORY/` is strictly `.gitignore`d and must NEVER be committed, published, or referenced with exploit details prior to coordinated upstream patching per `lefttosolve2/open-math-agents/SECURITY.md`.
6. **Windows Bracket-Path Safety:** On Windows paths containing `[...]`, always pass `-LiteralPath` to PowerShell file cmdlets.

## Core Commands
- Lean build & axiom audit: `cd lean && lake build && lake env lean VerifyAxioms.lean`
- Lean 6-kernel verification: `cd lean && lake comparator --config comparator.json --paranoid` (add `--inadvisably-no-sandbox` only on Windows where Linux `bwrap` is absent)
- Rust: `cd engines/rust && cargo test && cargo clippy --all-targets -- -D warnings`
- Zig: `zig test engines/zig/src/main.zig`
- Python verification suite: `python -m pytest -v tests/test_suite.py`
- Mutation testing: `python scripts/run_mutation_check.py`
- README axiom drift check: `python scripts/check_readme_axioms.py`
- Build Standard audit: `pwsh scripts/Audit-Repo.ps1 -Path .`
- Full reproduction: `just reproduce`
