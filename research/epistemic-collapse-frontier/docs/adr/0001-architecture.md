# ADR-0001: Zero-Mathlib, Zero-`Classical.choice` Six-Kernel Architecture & Two-Tier Epistemic Separation

- **Date:** 2026-12-07
- **Status:** Accepted
- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)

## Context
Automated formalization audits risk circularity if they rely on the same massive external library (`Mathlib`) or classical choice axioms (`Classical.choice`) whose unchecked interaction enabled the audited defects (such as `mo-172350`'s `PrimeSpectrum` bypass or `arxiv-2609.27384`'s regularity asymmetry). Furthermore, combining Lean proofs with numerical/quantum simulation scripts without explicit trust boundaries risks confusing heuristic checks with formal theorems.

## Decision
1. **Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Core:** Every theorem in `lean/LtsEpistemic/` builds purely on Lean 4.35.0 Core (`Init`) with `autoImplicit = false` and zero `Classical.choice` across all 38 audited theorems (enforced strictly by `scripts/verify_lean_six_kernels.py` and `lean/VerifyAxioms.lean`).
2. **Six-Kernel Independent Re-Verification:** Export the complete `AllTargets` environment via `leanexport` and recheck independently with `lake build --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, plus 3 live negative tamper gates.
3. **Explicitly Separated Nine-Stack Differential Layer:** Cross-check concrete algebraic, combinatorial, and lexer theorems across Safe Rust, Zig, ISO C11 (+ UBSan + mutation suite), C++20 `constexpr`, x86-64 Assembly, Eshkol R7RS Scheme, Moonlab WASM, QGTL C11, and QRNG C11 sharing unanimous FNV-1a64 digest `898c7cd80bcb3456`, explicitly documented in every report and paper section as **outside the Lean formal trust base**.

## Consequences
- **Positive:** Fast (~14s) clean builds with zero Mathlib cache bloat, complete immunity to `Classical.choice` leaks, and cryptographically independent cross-kernel verification across 6 independent checkers.
- **Trade-off:** Continuous real-analysis conjectures (e.g., `[0, 1]` measure spaces in `arXiv:2609.27384`) are modeled via exact discrete rational analogs (`RatQ`) and explicitly delimited in `STATEMENT_FIDELITY.md` and `LIMITATIONS.md`.
