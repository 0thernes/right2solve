# 0003. Entity-Blind Zero-Mathlib Zero-`Classical.choice` Lean 4.35.0 Scoring

- **Status:** Accepted
- **Date:** 2026-12-05
- **Decider:** Alexander Stephen Donahue (`0thernes`)

## Context

Comparing `0thernes` against `lefttosolve.com` leaders invites accusations of custom score engineering if formulas branch per entity, rely on opaque floating-point approximations (`log10`, `RCTI` hand-overrides), or depend on heavy trusted codebases (`Mathlib` + `Classical.choice`).

## Decision

1. Formalize one single **entity-blind** scoring engine (`Right2SolveScoring`) in **Lean 4.35.0 with zero Mathlib (`0` `Classical.choice`, axioms strictly within `[propext, Quot.sound]`, `autoImplicit = false`, `module` headers)** over raw integer `EntityMetrics`.
2. Replace `log10` floats with exact integer `Nat.log2` and represent tenths `0.0..100.0` as exact scaled integers `0..1000` (`ormec1000` in `0..100000`).
3. Prove universal bounds, monotonicity, strict dominance across all integer simplex weights with `wC <= 50`, LTS ledger conservation, AND an explicit adversarial honesty theorem proving LTS `#1` (`jleguina`) strictly beats `0thernes` at pure speed (`wC = 100`).
4. Enforce bit-exact differential parity across Lean 4.35.0, Python `fractions.Fraction` (`scripts/verify_scoring_oracle.py`), and TypeScript (`web/src/lib/scoring.ts`).

## Alternatives Considered

- **Full Mathlib + Real/Float Arithmetic:** Bloats trusted computing base, pulls `Classical.choice`, and prevents exact integer equality against JS/Python.
- **Unverified TypeScript-Only Formula:** Lacks kernel-checked guarantees over the full `wC <= 50` simplex.

## Consequences

- Any reviewer can verify or tamper-test every scoring theorem locally with `lake build --wfail && lake env lean VerifyAxioms.lean`.
- Zero floating-point drift across the web simulator, Python pipeline, and AMS-LaTeX white paper.
