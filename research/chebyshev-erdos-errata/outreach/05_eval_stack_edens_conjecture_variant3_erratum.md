# Respectful Scope Clarification on `Eval-stack/edens-conjecture` Variant 3 (`EmbeddedStrange`)

- **Target Repository:** `https://github.com/Eval-stack/edens-conjecture` (audited 2026-12-06)
- **Finding Classification (R7):** `gap` (definition-fidelity gap strictly localized to Variant 3 `EmbeddedStrange`)
- **Reviewer:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)

## First: Affirmation of `MainProof` on Variants 1, 2, and 4
We independently audited `Eval-stack/edens-conjecture` and explicitly affirm that **`MainProof` validly formalizes and refutes Variants 1, 2, and 4** as stated. Nothing in this note challenges those results.

## Scope Gap in Variant 3 (`EmbeddedStrange`)
Variant 3 (`EmbeddedStrange`) characterizes a "strange attractor" using compact invariance, non-integer fractal dimension, and minimal-fiber conditions, **without requiring either topological transitivity or sensitive dependence on initial conditions (positive Lyapunov exponent)**.

In `lean/LtsChebyshevErdos/EdenStrangeSeparation.lean` (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0, verified across 6 independent kernels), we prove a constructive strict separation:
- **`cantorComb_is_isometry`:** An explicit Cantor comb of irrational-rotation 2-tori acts as a global isometry (Lyapunov exponent identically 0).
- **`cantorComb_not_sensitive`:** It fails sensitive dependence on initial conditions.
- **`cantorComb_not_topologically_transitive`:** It is disconnected across invariant Cantor fibers and fails topological transitivity.
- **`eden_variant3_strict_separation`:** It nevertheless satisfies the weakened Variant 3 predicate.
- **`doubling_is_sensitive`:** Non-vacuity witness confirming our sensitivity predicate is genuinely inhabited by the dyadic expanding map $x \mapsto 2x$.

## Constructive Recommendation
To align Variant 3 faithfully with the dynamical-systems notion of a strange attractor in Eden (1990, `doi:10.1016/0022-247X(90)90198-O`), we recommend adding two explicit clauses to `EmbeddedStrange`:
1. Topological transitivity (existence of a dense orbit on the attractor), and
2. Sensitive dependence on initial conditions (or a positive maximal Lyapunov exponent on a set of positive invariant measure).
