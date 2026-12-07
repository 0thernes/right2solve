<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue (@0thernes) -->
<!-- Official lefttosolve2/open-math-agents review-report.yml schema (non-PR) -->

### Problem or step id

oeis-a164735

### Finding

A reduction step (H1, H2, ...) is false

### Pull request concerned (if any)

wiki.lefttosolve.com char-1,086 truncation collision

### Evidence

On `wiki.lefttosolve.com/api/reuse?state=all`, `oeis-a164735` (Kauers & Koutschan JIS 26 (2023) Conjecture 23 — decimal Kaprekar 3-cycles) is falsely marked `openNeeded = 0` because two complementary hypotheses (`balanced` vs `~balanced`) share an identical 1,085-char prefix and diverge at character 1,086 (past the ~950-char hash cutoff).

In `suites/lts-forensic-soundness-frontier/lean/LtsFrontier/KaprekarCycles.lean` (6 kernels, 0 Mathlib, 0 `Classical.choice`), we constructively prove the exact unbalanced `8+2(a+b+c)` and canonical balanced `bal3Canon` 3-cycle families together with the Kauers-Koutschan degree-23 generating function and order-23 recurrence (`A164735(n) >= F3(n)` for all `n`), and exhaustively verify equality through `n = 35` (`4,868,562` output histograms in Safe Rust).
Full proofs: https://github.com/0thernes/right2solve

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
