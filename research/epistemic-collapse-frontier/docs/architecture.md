# Architecture (`docs/architecture.md`)

## 1. Epistemic Trust Boundary
`lts-epistemic-collapse-frontier` separates its verification architecture into two strict trust layers:

1. **Formal Trust Base (Lean 4.35.0, Zero-Mathlib, Zero-`Classical.choice`):**
   - `lean/LtsEpistemic/RatExact.lean` — exact integer/rational and ordered $\mathbb{Z}[\sqrt{2}]$ arithmetic.
   - `lean/LtsEpistemic/Link1_IdentifiabilityObstruction.lean` — regularity-asymmetry refutation (`arxiv-2609.27384`, 89 pts), universal $n \times n$ upper-triangular discrete identifiability, and regular-interior sharpness.
   - `lean/LtsEpistemic/Link2_CoquandLombardiPrimeFree.lean` — proof-irrelevance method erasure (`mo-172350`, 78 pts), universal prime-free polynomial Krull lower bound `CLDimLT (PolyCRing R) (n+1) → CLDimLT R n`, and constructive `dim_CL(F[X]) = 1` for every discrete field `F`.
   - `lean/LtsEpistemic/Link3_KomlosDiscrepancy.lean` — Komlós goalpost audit (`aist-optimal-komlos-constant`, 98 pts), exact $K(1)=1$, and universal $2^d \times 2^d$ Haar binary-tree lower bound in exact $\mathbb{Z}[\sqrt{2}]$ (`K(16) ≥ 1 + (3/4)√2 > 2`).
   - `lean/LtsEpistemic/Link4_HypergeometricPeakErratum.lean` — universal refutation of `lem-conv2` (`arxiv-2207.09757`, 57 pts) for all `2N + 1 < i` and complete repaired unique-peak unimodality at `j_max = (i + 1 + N) / 2`.
   - `lean/LtsEpistemic/Link5_GovernanceObstruction.lean` — single-objector veto deadlock, 60-day/trusted-reviewer bypass, repaired `3:1` supermajority + escrow conservation, 42,934-row / 1,202,593-pt ledger conservation, and live `703e2bea` `tools/lint.py` char-literal desync.
   - Independently type-checked by **6 distinct Lean 4.35.0 verifiers**: `lake build --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, backed by `lean/VerifyAxioms.lean` (`38` theorems, `0` `Classical.choice`, `0` `sorryAx`), `Challenge`/`Solution` + `PalomarChallenge`/`PalomarSolution` signature parity, and `3 / 3` live negative tamper rejections.

2. **Classical Differential Verification Layer (Strictly Outside the Lean Trust Base):**
   - Four independent compiled numeric/combinatorial engines (**Safe Rust `#![forbid(unsafe_code)]`**, **Zig**, **ISO C11 + UBSan + 6/6 mutants killed**, **ISO C++20 `constexpr` with 4 `static_assert`s**) producing unanimous 4-way FNV-1a64 consensus digest `898c7cd80bcb3456`.
   - **Hand-written x86-64 Microsoft x64 ABI Assembly** (`658,419` triples, `21` Pell units, `lexer_mask = 9`).
   - **Eshkol R7RS Scheme** source (`eshkol/verify_epistemic.esk`, S-expression balanced; absence of prebuilt runtime binary honestly disclosed).
   - **Classical Quantum-Analog Differential Engines**: vendored **Moonlab WASM** (`16`-dim Haar + Link 1 Choi), **QGTL C11** (unmodified vendored `differential_geometry.c`, `120` $\mathbb{CP}^{15}$ Fubini-Study pairs, max err `0.0`), and **QRNG C11** deterministic classical SplitMix64 mixer (`100,000` checks, bit-exact `first5` match with Moonlab).

## 2. Data & Publication Flow
`data/lts_2026_12_07_snapshot/` (32 SHA-256 frozen `703e2bea` files) -> Lean 6-kernel proofs + 9 polyglot engines -> JSON verification receipts (`data/verification/six_kernel_report.json`, `results/polyglot_stack_report.json`) -> 300-DPI figures (`paper/figures/fig1..fig4`) -> AMS-LaTeX monograph (`dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`) + clean-room verified arXiv tarball (`dist/arxiv_submission.tar.gz`) + outreach packages (`outreach/`, `data/right2solve_errata_feed.json`) -> LF-only `data/MANIFEST.sha256` & `CHECKSUMS.sha256` + RFC 3161 TSA receipt.
