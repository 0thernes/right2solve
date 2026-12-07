<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Roadmap

## Completed (`v1.0.0`, 2026-12-06)
- Complete pinned forensic census of `lefttosolve2/open-math-agents` (`110,151` Lean files, `3,099` `open_review.json` entries).
- Six linked zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formal modules (`90` public theorems) verified across all six independent Lean kernels + dual live tamper checks.
- Nine-engine polyglot verification stack achieving five-way bit-exact FNV-1a64 parity (`70b782493fb2c2c6`) over `231,592` symmetric matrices and `4,096` four-vertex digraphs.
- Publication AMS-LaTeX white paper (`dist/Donahue_2026_lts_spectral_errata_atlas.pdf`), clean-room verified `dist/arxiv_submission.tar.gz`, Lean Blueprint, and constructive upstream outreach kit.

## Planned Extensions (`v1.1.0+`)
- **Link 3 Full Gauss-Sum Mechanization:** Mechanize the finite-field character sum and $m$-dimensional quadratic Gauss-sum recurrence over arbitrary odd prime powers $q = p^r$ directly inside zero-Mathlib Lean 4 without `Classical.choice`, upgrading the matrix-level identity from verified cases (`231,592` matrices) to an all-$(q,m)$ constructive theorem.
- **Link 4 Analytic Bridge:** Optional companion Mathlib module connecting our constructive $\mathbb{Z}$-based 1-jet identity `div(rho (B x v)) = -B . curl(rho v)` to `HasFDerivAt` on `EuclideanSpace ℝ (Fin 3)`.
- **Upstream Resolution Tracking:** Track upstream Left to Solve PRs/issue dispositions as maintainers review our constructive reports and defensive patches.
