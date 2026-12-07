<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0001: Zero-Mathlib Lean 4.35.0 Architecture for Six-Kernel Verification

- **Date:** 2026-12-06
- **Status:** Accepted

## Context
Dependence on Mathlib adds gigabytes of transitive declarations, slows clean builds, and increases export size for independent kernel replay (`lean4lean`, `nanoda`, `con-leche`, `con-ron`).

## Decision
Implement every formal erratum (E1--E6) and the entire positive Track B Order-Invariant FO Collapse Theorem (including de Bruijn FO syntax, computable semantics, constructive pigeonhole, and the `(2^q - 1)`-threshold Ehrenfeucht--Fraisse back-and-forth game) in **zero-Mathlib Lean 4.35.0** with `autoImplicit = false` and Palomar `module` headers.

## Consequences
- Clean full builds take < 15 seconds.
- `lake comparator --paranoid` replays all 2,558 exported declarations across all **six** independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, `Lean default`) in under 30 seconds.
- Exact correspondences to Mathlib-backed upstream LTS files are documented line-by-line in `docs/STATEMENT_FIDELITY.md`.
