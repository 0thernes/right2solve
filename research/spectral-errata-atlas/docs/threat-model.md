<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Threat Model (`docs/threat-model.md`)

## 1. Assets & Trust Boundaries
1. **Formal Proof Integrity (`lean/`):** Protection against hidden `sorry`, `admit`, `Classical.choice`, custom `axiom`, `native_decide`, `@[extern]`, or signature drift between `PalomarChallenge.lean` and `PalomarSolution.lean`.
2. **Computational Oracle Integrity (`c/`, `asm/`, `cpp/`, `rust/`, `zig/`, `python/`, `eshkol/`):** Protection against integer overflow, subtle sign errors, UB, or silent disagreement across languages.
3. **Coordinated Disclosure Confidentiality:** Guaranteeing zero concrete exploit strings targeting upstream `tools/lint.py` enter any public file, git commit, PDF, or archival mirror.
4. **Epistemic Integrity:** Preventing IEEE-754 `float64` diagnostics (Moonlab/QGTL) or classical deterministic PRNGs (QRNG mixer) from being conflated with formal proofs or physical quantum randomness.
5. **Credential Hygiene:** Zero API keys, OAuth tokens, or secrets committed to git.

## 2. Threat Matrix & Mitigations

| Threat | Mitigation | Automated Gate / Verification |
| :--- | :--- | :--- |
| Lean kernel bug or hidden axiom | Zero-Mathlib Lean 4.35.0 audited by `VerifyAxioms.lean` (`38/38` zero `Classical.choice`) + **6 independent Lean kernels** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) + dual live tamper tests | `scripts/verify_lean_six_kernels.py`, `scripts/check_readme_axioms.py` |
| Statement mismatch / vacuous proof | Palomar 22/22 literal signature comparator + 6 constructive `NonVacuity.lean` witnesses + 6 `AdversarialTests.lean` boundary proofs | `lean/PalomarChallenge.lean`, `STATEMENT_FIDELITY.md` |
| Oracle arithmetic bug / UB / overflow | Five mutually independent exact engines (Safe Rust `#![forbid(unsafe_code)]`, Zig 0.17, ISO C11 `-Werror -pedantic` + NASM ASM, ISO C++20 `__int128`, Python `Fraction`) cross-checked bit-for-bit on FNV-1a64 `70b782493fb2c2c6` + Hypothesis property & mutation tests | `scripts/run_polyglot_stack.py`, `tests/test_all.py` |
| Accidental leak of embargoed upstream exploit | Strictly isolated private dossier in local scratch directory outside repo; regex scan across all public repo files | `tests/test_all.py::test_no_embargoed_live_exploit_committed_in_public_repo` |
| Secret or `.env` commit | `.gitignore`, `.gitleaks.toml`, `Audit-Repo.ps1` secret scanner, informational CI `gitleaks` job | `scripts/Audit-Repo.ps1`, `.github/workflows/verify.yml` |
| Fabricated bibliographic citation | Live verification of every DOI against Crossref API and every MO question against StackExchange API | `scripts/verify_citations.py`, `results/citations_verification_receipt.json` |
