<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Limitations, Epistemic Boundaries, and Real-vs-Metaphor Distinction

Strict honesty about what is proved, what is boundedly exhausted, and what remains open is a foundational requirement of Build Standard v1.2.0 (`B41`).

## 1. Machine-Checked vs. Bounded Exhaustion vs. Open Problems
- **Unconditionally Proved for All n in N (Lean 4.35.0, 6 independent kernels, 0 `Classical.choice`):**
  - All 4 pipeline soundness obstructions (`SoundnessMetatheory.lean`).
  - Exact connectivity and chromatic collapse of `graphR` (kappa=7, chi=4) vs `graphG` (delta=7, kappa=3, chi>=6) (`Mo474314Refutation.lean`).
  - Global mass conservation, both Lyapunov laws, regular-cone order-3 isometry, singular period-2 family, and the **Complete Unbounded-Period Dichotomy** on `{2u <= v4}` (`KaprekarHomogeneous.lean`).
  - Exact lower-bound periodic families (`A164736` 6 families -> `F5(n)`, `A164735` unbalanced + balanced families -> `F3(n)`, infinite 7-cycles `6+2t`, both 5-digit 4-cycles) and their exact rational generating functions and linear recurrences (`KaprekarCycles.lean`).
- **Exhaustively Verified up to Finite Width Bounds (Outside Lean Trust Base):**
  - Upper-bound completeness `A164735(n) = F3(n)`, `A164736(n) = F5(n)`, zero 6-cycles, exact 4-cycle uniqueness at n=5, and exact 7-cycle parity are verified exhaustively for `1 <= n <= 35` in Safe Rust (`4,868,562` output histograms) and `1 <= n <= 28` in Zig (`1,421,511` output histograms).
  - Fiedler algebraic connectivity eigenvalues `lambda_2(R)=2.535898` and `lambda_2(G)=0.324112` are computed numerically via C++20 symmetric eigensolver (not formally interval-certified in Lean).
- **Explicitly Open (NOT Claimed Solved):**
  1. **MathOverflow 474314:** Whether every 7-connected 1-planar graph is 5-colorable remains **OPEN**. Our proof refutes the connectivity claim of `graphG` and shows `mo-474314` left the 7-connected question untouched.
  2. **Unbounded-Width Exhaustiveness (n > 35) for `A164735` and `A164736`:** Proving that zero additional sporadic 3-cycle or 5-cycle families appear at any arbitrary digit width `n > 35` remains open.
  3. **Homogeneous Dynamics Outside `{2u <= v4}`:** Full periodic orbit classification on `N^5 \ {2u <= v4}` remains open.

## 2. Real vs. Metaphor Disclosure (Classical RNG Companion)
- The vendored component `third_party/quantum_rng` (MIT license) is used strictly as a **classical deterministic seeded PRNG** (`seed = "lts-forensic-soundness-frontier-2026"`) for differential fuzzing outside the Lean trust base. It does **not** use quantum hardware, makes zero quantum-speedup or true-quantum-entropy claims, and sits completely outside the Lean formal verification boundary.
- `third_party/qgtl` (`oracles/third_party_companion/qgtl_kaprekar_manifold.c` -> `results/qgtl_companion.json`) and `third_party/moonlab` (`oracles/third_party_companion/moonlab_mo474314_companion.cjs` -> `results/moonlab_companion.json`) are executed strictly as **classical C differential-geometry and classical WASM CPU state-vector companions** outside the Lean trust base, with zero quantum hardware or quantum-advantage claims.

## 3. Temporal Scope of Forensic Audit
- All audit metrics on `lefttosolve.com`, `wiki.lefttosolve.com`, and `open-math-agents` are pinned to OMA commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319` and snapshots captured on **2026-12-06**.

## 4. Peer Review & AI Assistance Disclosure
- This work is an independent technical preprint (**not peer reviewed**). AI coding assistants were used under direct human direction; all mathematical claims are mechanically audited by 6 independent Lean kernels and 6 independent native engines.
