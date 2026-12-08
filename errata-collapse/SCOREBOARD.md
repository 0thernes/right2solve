<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Live Local Verification Scoreboard (`0thernes/right2solve` :: `errata-collapse/`)

- **Generated (UTC):** `2026-12-08T01:54:11Z` (deterministic from verified local artifacts; zero fabricated external leaderboard points)
- **Author:** `Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)` · **GitHub / LTS Handle:** `0thernes`
- **Live LTS Merged-PR Points:** `0` *(zero PRs submitted by design; sanctioned non-PR review-report channels used)*

## Formal Verification & Engineering Receipts

| Metric | Verified Value | Source Artifact |
|---|---:|---|
| Lean Toolchain (Zero-Mathlib) | `leanprover/lean4:v4.35.0` | `lean/lean-toolchain`, `lean/lake-manifest.json` |
| Independent Lean Kernels Accepted | `6 / 6` | `lean/comparator.json` (`lake comparator --paranoid`) |
| Challenge / Solution Headline Theorems | `11` | `lean/Challenge.lean`, `lean/Solution.lean` |
| Audited Headline Declarations (`#print axioms`) | `37` | `results/AXIOMS.txt` |
| Zero-Axiom Theorems | `6` | `results/AXIOMS.txt` |
| Zero-`Classical.choice` Theorems | `26` | `results/AXIOMS.txt` |
| Forbidden Axiom / `sorryAx` Violations | `0` | `results/AXIOMS.txt` |
| Formalized LTS Errata Modules (`E1`–`E6`, `E8`) | `7` | `data/errata_e1_e7_manifest.json` |
| Flagged LTS Proofs Still Live on `main` (`c9fb3b6d83a4`) | `1,786` | `data/lts_corpus_census.json` |
| Live Verified Non-PR GitHub Receipts (`@0thernes`) | `8` | `outreach/LIVE_DISPATCH_RECEIPTS_2026_12_07.md` |
| Differential Oracle Engines (Bit-Exact `16/16`) | `5` | Rust, Zig, C11+x86-64 NASM ASM, C++20, Python |
| Live x86-64 NASM ASM vs. C11 Checks | `30,000` (`0` mismatches) | `engines/c_asm/` |
| C++20 Exhaustive Minimax EF `q=2` Games | `625` (`0` mismatches) | `engines/cpp/` |
| Mutation Testing Kill Rate | `5 / 5` (`100.0%`) | `results/mutation_report.json` |

## Headline Positive Mathematical Theorems (Zero-Mathlib Lean 4.35.0)

- `LTSErrataCollapse.IntLinAlg.exists_nonzero_int_kernel (fraction-free integer Gaussian elimination for every r x n matrix with r < n)`
- `LTSErrataCollapse.E8.e8_exact_global_triangulation_iff (exact global Z^n triangulation iff m >= n+1 for all n >= 1, plus n=0 boundary)`
- `LTSErrataCollapse.EF.ef_sentence_threshold_invariant (exact (2^q - 1)-threshold Ehrenfeucht-Fraisse invariance)`
- `LTSErrataCollapse.Collapse.order_invariant_collapse_tw0 (constructive k=0 Order-Invariant FO Collapse + executable compiler)`
- `LTSErrataCollapse.Sharpness.ef_threshold_sharp (infinite-family exact sharpness of 2^q - 1 for every q >= 1 via binary-splitting FO formulas)`

## Live Verified Non-PR `lefttosolve2/open-math-agents` Receipts

- https://github.com/lefttosolve2/open-math-agents/issues/194884#issuecomment-7482871252
- https://github.com/lefttosolve2/open-math-agents/issues/195877#issuecomment-7482903600
- https://github.com/lefttosolve2/open-math-agents/issues/197480#issuecomment-7482832479
- https://github.com/lefttosolve2/open-math-agents/issues/198835#issuecomment-7482886298
- https://github.com/lefttosolve2/open-math-agents/issues/204086#issuecomment-7482856554
- https://github.com/lefttosolve2/open-math-agents/issues/204345#issuecomment-7482844404
- https://github.com/lefttosolve2/open-math-agents/issues/221535#issuecomment-7482921033
- https://github.com/lefttosolve2/open-math-agents/issues/221607
