<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue (@0thernes) -->
<!-- Official lefttosolve2/open-math-agents review-report.yml schema (non-PR) -->

### Problem or step id

mo-474314

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

Zenodo 10.5281/zenodo.24770135 / proofs/mo-474314.lean

### Evidence

MathOverflow 474314 asks whether every **7-connected** 1-planar graph is 5-colorable. `statements/mo-474314.lean` encoded **minimum degree >= 7** (`delta(G) >= 7`) instead of **7-vertex-connectivity** (`kappa(G) >= 7`).

Importing `graphR` (24v, 84e) and `graphG` (48v, 177e) verbatim from `proofs/mo-474314.lean` (Zenodo `10.5281/zenodo.24770135`) into our zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 module (`suites/lts-forensic-soundness-frontier/lean/LtsFrontier/Mo474314Refutation.lean`, verified across 6 independent Lean kernels + Safe Rust, Zig, C11/ASM, C++20):
- `graphR`: exact `kappa(R) = 7` (constructive Menger 7-disjoint-path certificates across all 192 non-adjacent pairs), `chi(R) = 4`, Fiedler `lambda_2(R) = 2.535898`.
- `graphG`: `delta(G) = 7`, induced `K_6 = {inl 0, inl 1, inl 2, inr 3, inr 4, inr 5}` forcing `chi(G) >= 6`, but **exact `kappa(G) = 3`** witnessed by explicit separator `S = [Sum.inl 0, Sum.inl 1, Sum.inl 2]` disconnecting Copy 1 from Copy 2, with a **7.824x Fiedler collapse** (`lambda_2(G) = 0.324112`).
- By Huang & Zhang (arXiv:2605.06378, May 2026), no 7-connected 1-planar graph contains `K_5` or `K_6`. Thus MathOverflow 474314 remains OPEN.
Full 6-kernel proofs & white paper: https://github.com/0thernes/right2solve

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
