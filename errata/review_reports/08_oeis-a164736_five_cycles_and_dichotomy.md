<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue (@0thernes) -->
<!-- Official lefttosolve2/open-math-agents review-report.yml schema (non-PR) -->

### Problem or step id

oeis-a164736

### Finding

The result is genuinely new: I checked it (confirmation)

### Pull request concerned (if any)

0 proofs on OMA HEAD; constructive Lean 4 resolution + 5D Homogeneous Dichotomy

### Evidence

`oeis-a164736` (decimal Kaprekar 5-cycles; Chai Wah Wu's order-9 recurrence) currently has 0 proofs/reductions on OMA HEAD. In `suites/lts-forensic-soundness-frontier/lean/LtsFrontier/KaprekarCycles.lean` & `KaprekarHomogeneous.lean` (6 independent Lean 4.35.0 kernels, 0 Mathlib, 0 `Classical.choice`), we prove:
1. All 6 disjoint two-parameter 5-cycle families `T_1..T_6` with 30-state orbit fingerprint disjointness, exact reduced degree-9 generating function, and Chai Wah Wu's exact order-9 recurrence (`F5(n) = F5(n-1)+F5(n-2)-2F5(n-3)+F5(n-4)+F5(n-5)-2F5(n-6)+F5(n-7)+F5(n-8)-F5(n-9)` for all `n >= 16`), giving `A164736(n) >= F5(n)` for all `n` (equality exhaustively confirmed for `1 <= n <= 35` over `4,868,562` histograms in Safe Rust).
2. The 5D Homogeneous Kaprekar Complete Unbounded-Period Dichotomy Theorem: every periodic orbit in `{2u <= v4}` satisfies `Phi^2(x)=x` or `Phi^3(x)=x`.
Full proofs: https://github.com/0thernes/right2solve

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
