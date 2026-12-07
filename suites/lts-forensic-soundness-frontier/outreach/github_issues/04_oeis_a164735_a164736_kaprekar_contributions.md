<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Constructive Contribution: Zero-`Classical.choice` Lean 4.35.0 Proofs for `OEIS A164735`, `OEIS A164736`, and Homogeneous Kaprekar Dichotomy

**Author:** Alexander Stephen Donahue (Independent Researcher, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
**Repository:** `https://github.com/0thernes/lts-forensic-soundness-frontier`

## Motivation
During our audit of `wiki.lefttosolve.com`, we noted that `oeis-a164735` (Kauers & Koutschan JIS 26 (2023) Conjecture 23 — decimal Kaprekar 3-cycles) suffered a prefix-truncation collision at character 1,086 (`balanced` vs `~balanced`), while `oeis-a164736` (Chai Wah Wu's order-9 recurrence for 5-cycles) had zero proofs or reductions on OMA.

## Verified Results Contributed (Zero Mathlib, Zero `Classical.choice`, 6 Independent Lean Kernels)
1. **Homogeneous 5D Kaprekar Lyapunov & Complete Unbounded-Period Dichotomy (`KaprekarHomogeneous.lean`, 37 theorems):**
   - Exact mass conservation `M' = M`, global Lyapunov `u' <= u`, second Lyapunov `min(v1, 2u)` non-decreasing on `{2u <= v4}`, regular-cone order-3 isometry, singular 2-parameter period-2 family, and the **Complete Unbounded-Period Dichotomy**: every periodic orbit remaining in `{2u <= v4}` satisfies `Phi^2(x) = x` or `Phi^3(x) = x` (zero periods >= 4 at arbitrary width).
2. **OEIS A164736 5-Cycles (`KaprekarCycles.lean`):**
   - Universal affine renormalization lemmas (`kapStep_shift_eNZ_e36`, `kapStep_shift_e36`), all 6 disjoint 2-parameter 5-cycle families + 30-state orbit disjointness + exact reduced degree-9 generating function & Chai Wah Wu order-9 recurrence (`n >= 16`), establishing `A164736(n) >= F5(n)` for all `n` (with exhaustive upper-bound equality confirmed through `n = 35` over `4,868,562` histograms in Safe Rust).
3. **OEIS A164735 3-Cycles, 7-Cycles, and 4-Cycles (`KaprekarCycles.lean`):**
   - Unbalanced `8+2(a+b+c)` and balanced `bal3Canon` 3-cycle families + Kauers–Koutschan degree-23 generating function & order-23 recurrence (`n >= 26`), establishing `A164735(n) >= F3(n)` for all `n` (exhausted through `n = 35`), plus the infinite 7-cycle family (`6 + 2t`) and both 5-digit 4-cycles (`61974`, `62964`).

## Honest Epistemic Scope
All lower-bound families, disjointness proofs, generating functions, recurrences, and the homogeneous cone dichotomy are machine-checked unconditionally for all `n` across 6 independent Lean 4.35.0 kernels. Full upper-bound exhaustiveness (`A164735(n) <= F3(n)`, `A164736(n) <= F5(n)`) is exhaustively verified for `n <= 35` in Safe Rust and remains explicitly noted as open for arbitrary `n > 35`.
