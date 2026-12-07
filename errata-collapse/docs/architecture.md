<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Architecture

`lts-errata-collapse-suite` is organized into five decoupled verification layers:

1. **Cryptographic Forensic Evidence (`data/`, `scripts/extract_lts_evidence.py`):**
   Deterministically summarizes read-only snapshots of `lefttosolve2/open-math-agents` commit `c9fb3b6d83a4` and SHA-256-hashed live `wiki.lefttosolve.com` JSON responses, sealed by `data/MANIFEST.sha256`.
2. **Zero-Mathlib Lean 4.35.0 Proof Library (`lean/LTSErrataCollapse/`):**
   - Track A (`Hilbert12Erratum`, `FinalStateErratum`, `BostErratum`, `ManinErratum`, `HolyhedronErratum`, `OrderInvariantErratum`): formal errata proofs E1--E6 + statement repairs.
   - Track B (`FOLanguage`, `EhrenfeuchtFraisse`, `ThresholdNormalForm`): constructive `(2^q - 1)`-threshold Ehrenfeucht--Fraisse game and executable normal-form compiler `compileToUnordered` discharging full treewidth-0 Order-Invariant FO Collapse.
   - Verification harness (`Challenge.lean`, `Solution.lean`, `comparator.json`, `VerifyAxioms.lean`, `NonVacuity.lean`, `AdversarialTests.lean`): verified across all 6 bundled Lean 4.35.0 kernels.
3. **Five-Language + x86-64 NASM Assembly Differential Oracles (`engines/`, `scripts/oracle_py.py`):**
   Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17.0, ISO C11 linked with hand-written x86-64 NASM assembly (Win64 + SysV64), C++20 exhaustive minimax EF game solver, and pure-Python reference oracle.
4. **Automated Falsification & Hardening Suite (`tests/test_suite.py`, `scripts/run_mutation_check.py`, `scripts/check_readme_axioms.py`):**
   Checks SHA-256 manifests, live Lean negative tamper rejections, 5-way oracle agreement, Hypothesis properties, metamorphic invariance, and 100% mutant kill rate.
5. **Publication & Outreach Layer (`paper/`, `dist/`, `outreach/`):**
   Zero-warning 9-page AMS-LaTeX preprint + clean-room arXiv tarball + collegial GitHub/email errata drafts. Private security disclosures live strictly in gitignored `PRIVATE_SECURITY_ADVISORY/`.
