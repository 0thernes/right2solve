<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Constructive Erratum: `mo-474314` (`statements/mo-474314.lean` & `proofs/mo-474314.lean`)

**Target commit audited:** `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319` (2026-12-06)
**Related Zenodo record:** `10.5281/zenodo.24770135`
**Author of Erratum:** Alexander Stephen Donahue (Independent Researcher, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)

## Summary
MathOverflow question 474314 asks whether every **7-connected** 1-planar graph is 5-colorable.
In `statements/mo-474314.lean`, the hypothesis was formalized using **minimum degree >= 7** (`delta(G) >= 7`) rather than **7-vertex-connectivity** (`kappa(G) >= 7`). Consequently, `proofs/mo-474314.lean` validly closes the `Or.inr` disproof branch for minimum-degree-7 1-planar graphs, but **does not resolve MathOverflow 474314**.

## Machine-Checked Refutation of 7-Connectivity
Importing the adjacency tables of `graphR` (24 vertices, 84 edges) and `graphG` (48 vertices, 177 edges) verbatim from `proofs/mo-474314.lean` into our zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 module (`lean/LtsFrontier/Mo474314Refutation.lean`, verified by 6 independent Lean kernels and cross-checked in Safe Rust, Zig, ISO C11/ASM, and C++20), we prove:

| Graph | Vertices | Edges | Min. Degree `delta` | Exact Vertex Connectivity `kappa` | Chromatic Number `chi` | Fiedler Eigenvalue `lambda_2` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `graphR` | 24 | 84 | 7 | **7** (explicit 7-disjoint-path Menger certificate for all 192 non-adjacent pairs) | **4** | `2.535898` |
| `graphG` | 48 | 177 | 7 | **3** (explicit 3-vertex separator `[Sum.inl 0, Sum.inl 1, Sum.inl 2]`) | **>= 6** (induced `K_6`) | `0.324112` (**7.824x collapse**) |

### Explicit 3-Vertex Separator
Deleting `S = {Sum.inl 0, Sum.inl 1, Sum.inl 2}` completely disconnects the 21 remaining vertices of Copy 1 (`Sum.inl 3..23`) from all 24 vertices of Copy 2 (`Sum.inr 0..23`), proving `not (VertexConnected adjG 4)` and `not (VertexConnected adjG 7)`.

### Why Local Repair Cannot Resolve MathOverflow 474314
`graphG` defeats 5-colorability strictly via the `K_6` clique `{inl 0, inl 1, inl 2, inr 3, inr 4, inr 5}` formed across its `K_{3,3}` bridge. By Huang & Zhang ([arXiv:2605.06378](https://arxiv.org/abs/2605.06378), May 2026), **no 7-connected 1-planar graph contains `K_5` or `K_6`**. Thus MathOverflow 474314 remains open.

## Recommended Action
1. Re-tag `mo-474314` in OMA metadata and `lefttosolve.com` as *"Solved for weaker hypothesis (`delta >= 7`); original 7-connected MathOverflow 474314 remains OPEN"*.
2. Add a corrected formal statement `mo-474314-7connected` requiring true 7-vertex-connectivity (`kappa(G) >= 7`).
3. Full Lean 4.35.0 proofs and reproducibility scripts are available at `https://github.com/0thernes/lts-forensic-soundness-frontier`.
