<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog (`CHANGELOG.md`)

All notable changes to `lts-formal-errata-frontier` are documented here following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION` = `1.0.0`).

## [1.0.0] - 2026-12-06
### Added
- **Commit-Pinned Three-Site LTS Evidence Corpus:** Locked 20 verbatim Apache-2.0 Lean fixtures from `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319` with SHA-256 digests (`data/lts_evidence/errata_corpus.json`) covering errata `E1`–`E9` and 24 live `@Oceanswave` inline modus-ponens reductions.
- **Seven-Link Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Suite (`lean/LTSFormalErrata/`):**
  - Link 1 (`OrderInvariantRepair.lean`): Full constructive Ehrenfeucht–Fraïssé game + `elimOrder` synthesis flipping LTS `E1` into a constructive collapse theorem at treewidth `0`.
  - Link 2 (`PolarityCollapse.lean`): Curry–Howard polarity duality, `GuardedSpec`, `UnitaryEvolutionModel`, and exact $\mathbb{Z}[x]$ cyclotomic factorizations.
  - Link 3 (`ManinRepair.lean`): `n=1` singleton proof + exact Dirichlet divisor lattice partition and non-asymptotic Manin linear bounds on $\mathbb{P}^1 \subset \mathbb{P}^2$.
  - Link 4 (`BostTopologyRepair.lean`): Indiscrete `TwoPt` non-$T_0$ proof + constructive finite $T_1$ discreteness and connected cardinality $\le 1$.
  - Link 5 (`HolyhedronRepair.lean`): Universal `j + 1 % n` vacuity proof + constructive 2D integer punctured-square witness.
  - Link 6 (`LintAndPlaceholderSoundness.lean`): Inline modus-ponens bypass proof, zero-information equivalence, structural guard soundness, and placeholder uniqueness guard.
  - Link 7 (`QuantumAuditBridge.lean`): Zero-Mathlib qubit ($d=2$) and Hesse qutrit ($d=3$, over $\mathbb{Z}[\omega]$) SIC-POVMs + exact Cauchy–Schwarz purity floor.
  - Full Palomar & Standard Comparator pairs (`Challenge`/`Solution`, `PalomarChallenge`/`PalomarSolution`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml`).
- **Six-Kernel Independent Verification:** Verified all 64 theorems across `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin` (strictly `[propext, Quot.sound]`), `con-leche --verified`, and `con-ron --verified` plus live negative tamper test.
- **Six-Language Polyglot Verification & Upstream Patch:** Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17.1, ISO C11 + x86-64 GAS Assembly, C++20, Eshkol (`eshkol-run -r`), Exact Python oracle, and tested `scripts/lts_lint_patch.py`.
- **Live Tsotchke Quantum & Statistical Verification:** Moonlab WASM statevector replay, QGTL Fubini–Study geometry, and pre-registered 64-batch paired `quantum_rng` vs `xorshift64*` control.
- **AMS-LaTeX Monograph & Collegial Outreach Pack:** 11-page PDF (`0` warnings, `0.00 pt` overfull hboxes), 4 publication vector figures, 11/11 live Crossref-verified DOIs, and ready-to-review GitHub issue/email dispatches (`outreach/`).
