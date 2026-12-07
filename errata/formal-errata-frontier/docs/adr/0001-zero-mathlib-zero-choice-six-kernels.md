<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR-0001: Zero-Mathlib, Zero-`Classical.choice`, Six-Kernel Lean 4.35.0 Formalization

- **Status:** Accepted (2026-12-06)
- **Context:** Auditing automated Mathlib proofs in Left to Solve revealed that heavyweight Mathlib dependencies obscure silent typeclass shadowing (`E1`) and bloat exported proof cones to hundreds of megabytes, complicating multi-kernel checking.
- **Decision:** Author all seven repair modules (`lean/LTSFormalErrata/`) strictly in zero-Mathlib Lean 4.35.0 (`Init`/`Prelude` only), enforce zero `Classical.choice` (`[propext, Quot.sound]` only), and re-check the compiled Palomar solution across all six independent Lean 4.35.0 kernels (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`).
- **Consequences:** Full build runs in ~1.8s, the exported transitive cone of 16 flagship roots is 17.02 MB, and `nanoda_bin` verifies the entire cone with `permitted_axioms = ["propext", "Quot.sound"]` and `unpermitted_axiom_hard_error = true`.
