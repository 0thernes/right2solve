---
target_repo: Eval-stack/edens-conjecture
template: ""
labels: []
title: "Scope Clarification on Variant 3 (EmbeddedStrange): Non-Chaotic Isometric Cantor Comb Separation (Variants 1, 2, 4 Affirmed)"
problem: "Eval-stack/edens-conjecture (Variant 3 EmbeddedStrange)"
kind: "Constructive Mathematical Scope Clarification (non-PR Issue)"
pr: ""
---

### Affirmation of `MainProof` on Variants 1, 2, and 4
We independently audited `Eval-stack/edens-conjecture` and explicitly affirm that **`MainProof` validly formalizes and refutes Variants 1, 2, and 4** as stated. Nothing in this report disputes those results.

### Localized Definition-Fidelity Gap in Variant 3 (`EmbeddedStrange`)
Variant 3 (`EmbeddedStrange`) characterizes a strange attractor via compact invariance, non-integer fractal dimension, and minimal-fiber conditions, **without requiring topological transitivity or sensitive dependence on initial conditions (positive Lyapunov exponent)**.

In `https://github.com/0thernes/right2solve` (`research/chebyshev-erdos-errata/lean/LtsChebyshevErdos/EdenStrangeSeparation.lean`, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0, verified across 6 independent Lean kernels), we construct an explicit strict separation:
- **`cantorComb_is_isometry`:** A Cantor comb of irrational-rotation 2-tori acts as a global isometry (Lyapunov exponent identically 0).
- **`cantorComb_not_sensitive`:** Fails sensitive dependence on initial conditions.
- **`cantorComb_not_topologically_transitive`:** Fails topological transitivity (disconnected across invariant Cantor fibers).
- **`eden_variant3_strict_separation`:** Satisfies the weakened Variant 3 predicate.
- **`doubling_is_sensitive`:** Non-vacuity witness showing the sensitivity predicate is genuinely inhabited by the dyadic expanding map $x \mapsto 2x$.

### Recommendation
Adding topological transitivity and sensitive dependence on initial conditions (or positive maximal Lyapunov exponent) to `EmbeddedStrange` closes this scope gap and aligns Variant 3 with Eden (1990, `doi:10.1016/0022-247X(90)90198-O`).
