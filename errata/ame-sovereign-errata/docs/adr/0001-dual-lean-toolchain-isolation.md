# ADR-0001: Dual-Toolchain Isolation (Lean 4.35.0 Sovereign Core vs. Lean 4.33.1 Mathlib Bridge)

- **Date:** 2026-12-06
- **Status:** Accepted
- **Author:** Alexander Stephen Donahue

## Context

Upstream `lefttosolve2/open-math-agents` and `google-deepmind/formal-conjectures` pin Lean `v4.33.1` with full Mathlib (~500 MB prebuilt `.olean` footprint), whereas multi-kernel export verification (`con-leche`, `con-ron`, `nanoda_bin`, `leanchecker-paranoid`) is fastest, cleanest, and maximally auditable on a self-contained zero-Mathlib Lean `v4.35.0` core.

## Decision

Maintain two strictly isolated directories:
1. `lean/` (`leanprover/lean4:v4.35.0`, zero Mathlib, 95 theorems): audited across all 6 independent kernels and checked with zero `Classical.choice` on 26/36 exported headline theorems.
2. `lean-bridge/` (`leanprover/lean4:v4.33.1`, Mathlib + `FormalConjectures`): 8 standalone drop-in proofs directly matching upstream `FormalConjectures` signatures (`OpenQuantumProblem35` and the 5 audited LTS problems).

## Consequences

- Independent verifiers can audit the entire mathematical core in seconds without downloading Mathlib.
- Upstream PR contributors can copy `lean-bridge/*.lean` directly into `open-math-agents` with zero signature translation friction.
