# CHANGELOG.md

## [1.0.0] — 2026-12-06
### Added
- Commit-pinned three-site forensic audit of Left to Solve (`9db35619ffed296f7d6feac02667428f597e31d8`, `data/lts_audit_metrics.json`).
- Zero-Mathlib Lean 4.35.0 sovereign core (`lean/LTSAudit/`, 95 theorems across 14 files) verified across 6 independent Lean kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) plus Palomar signature matching and live negative tamper rejection.
- Lean 4.33.1 Mathlib + `FormalConjectures` bridge (`lean-bridge/`, 8 files) proving all 4 unsolved `OpenQuantumProblem35` `R1.H2` steps (`ame_10_6`, `ame_11_3`, `ame_8_6`, `ame_11_6`) and 5 non-degenerate errata repairs (including universal Bouras Conjecture 1).
- 11-engine classical polyglot & quantum differential stack (Safe Rust, Zig, ISO C11, C11 100k Lexer Fuzzer, C11 Mutation Suite, C++20 `constexpr`, hand-written x86-64 Assembly, Moonlab WASM, QGTL C11, QRNG C11 classical mixer, Eshkol JIT).
- 11-page zero-overfull AMS-LaTeX preprint (`dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf`, `dist/arxiv_submission.tar.gz`) with 4 Okabe-Ito figures and 11 live-Crossref-verified DOIs.
- 10 constructive GitHub issue drafts and email drafts (`outreach/`).
- 3 x 1,000 indexed hardening suite (`scripts/harden_3x1000.py`, `HARDENING_INDEX.md`, `HARDENING_LOG.md`).
