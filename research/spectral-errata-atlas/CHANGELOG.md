<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Changelog

All notable changes to `lts-spectral-errata-atlas` are documented in this file.
Versioning follows [Semantic Versioning 2.0.0](https://semver.org/).

## [1.0.0] - 2026-12-06

### Added
- **Pinned Three-Site Forensic Audit:** Complete scan of `lefttosolve2/open-math-agents` at commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` (`110,151` Lean files, `3,099` confirmed `open_review.json` entries, `0` wild exploits, `5` degenerate/golf-corrupted proofs, `3` non-degenerate drift entries, `1` HTTP 404 missing proof artifact, `2` public static-gate defects, `1` embargoed private security finding, `2` valid calibration controls).
- **Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Library (`lean/LtsSpectralAtlas/`):** `90` public theorems (`68` library + `22` Palomar challenge targets) across six linked modules (`Link1`–`Link6`), `NonVacuity.lean`, `AdversarialTests.lean`, and `VerifyAxioms.lean` (`38/38` declarations strictly within `[]` or `[propext, Quot.sound]`).
- **Six-Kernel Independent Verification & Dual Live Tamper Checks (`scripts/verify_lean_six_kernels.py`):** Verified end-to-end across `lean 4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (`58,832` declarations), `con-ron --verified` (`58,832` declarations), and `nanoda_bin` (`60,301` declarations, `0` type errors), with both live negative tamper tests caught cleanly.
- **Nine-Engine Polyglot Stack (`scripts/run_polyglot_stack.py`):** Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17, ISO C11 + Win64 ABI x86-64 NASM Assembly, ISO C++20 (`__int128` Bareiss), Exact Python (`Fraction`), Eshkol AOT native compiler, Tsotchke Moonlab WASM (`numerical_approximation`), Tsotchke QGTL C11 (`numerical_approximation`), and Tsotchke QRNG deterministic 64-bit mixer (`120,000` trials, `0` failures), achieving five-way bit-exact FNV-1a64 parity (`70b782493fb2c2c6`) across `231,592` symmetric matrices and `4,096` four-vertex digraphs.
- **AMS-LaTeX White Paper & Archival Bundles:** Publication 15-page PDF (`dist/Donahue_2026_lts_spectral_errata_atlas.pdf`, `0.00 pt` hboxes, `0` TeX warnings, all 13 citations verified live against Crossref & MathOverflow API), clean-room verified `dist/arxiv_submission.tar.gz`, Lean Blueprint (`blueprint/README.md`), and constructive upstream errata reports + patches (`outreach/`).
- **Build Standard v1.2.0 & Playbook v1.3 Compliance:** Full 90-item `repo.yaml` schema-validated manifest, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `STATEMENT_FIDELITY.md`, `INDEX.md`, and 3-cycle `HARDENING_LOG.md`.
