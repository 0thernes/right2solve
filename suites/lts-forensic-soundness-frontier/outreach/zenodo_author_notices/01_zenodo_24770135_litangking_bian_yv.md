<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Scholarly Erratum Notice Regarding Zenodo `10.5281/zenodo.24770135` (`mo-474314`)

**To:** `litangking`, `bian, yv`, `bei, hanhai`, `freeman`, `12gg`, `SANG, YAN`, `JKLORI` (Authors of Zenodo `10.5281/zenodo.24770135`, *"A Formally Verified Disproof of Five-Colorability for Minimum-Degree-7 1-Planar Graphs"*, 2026)
**From:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`; `0_0@0thernes.art`)
**Date:** 2026-12-06

Dear Authors,

We note with appreciation that the title of your Zenodo preprint accurately describes your verified theorem as addressing **minimum-degree-7** 1-planar graphs. However, because `proofs/mo-474314.lean` closes the `mo-474314` problem entry on `lefttosolve.com` / `open-math-agents` (which tracks MathOverflow 474314 on **7-connected** 1-planar graphs), we write to share a formal, machine-checked erratum clarifying the exact connectivity boundary of your construction:

1. Your base 24-vertex graph `graphR` (84 edges) is genuinely **7-vertex-connected** (`kappa(R) = 7`, which we constructively certified via 7 explicit internally vertex-disjoint Menger paths for all 192 non-adjacent pairs) and **4-colorable** (`chi(R) = 4`), with Fiedler algebraic connectivity `lambda_2(R) = 2.535898`.
2. Your 48-vertex bridged graph `graphG` (177 edges) retains minimum degree `delta(G) = 7` and achieves `chi(G) >= 6` via an induced `K_6` across the `K_{3,3}` bridge, but its vertex connectivity collapses to **`kappa(G) = 3`**, witnessed by the explicit 3-vertex cut `S = {Sum.inl 0, Sum.inl 1, Sum.inl 2}` (which disconnects Copy 1 from Copy 2), accompanied by a **7.824x Fiedler spectral collapse** (`lambda_2(G) = 0.324112`).
3. Combined with Huang & Zhang (May 2026, `arXiv:2605.06378`), proving that no 7-connected 1-planar graph contains `K_5` or `K_6`, no local repair of the bridge can turn `graphG` into a counterexample to MathOverflow 474314.

We respectfully suggest adding a brief clarifying note in Zenodo version 2 explicitly stating that `kappa(graphG) = 3` and that the original 7-connected MathOverflow 474314 question remains open. Our complete zero-`Classical.choice` Lean 4.35.0 formalization and white paper are available at `https://github.com/0thernes/lts-forensic-soundness-frontier`.

Respectfully,
Alexander Stephen Donahue
