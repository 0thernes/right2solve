<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# ADR 0001: Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Formal Core

- **Status:** Accepted (2026-12-06)
- **Context:** Large external libraries such as Mathlib pull tens of thousands of declarations and routinely introduce `Classical.choice` through `Int.instLinearOrderPackage`, `Finset`, and real-number constructions, complicating independent multi-kernel verification (`con-leche`, `con-ron`, `nanoda_bin`) and enlarging the trusted codebase.
- **Decision:** Build `lean/LtsSpectralAtlas/` strictly atop Lean 4.35.0 `Init` with **zero Mathlib dependencies** and enforce **zero `Classical.choice`** across all 38 audited declarations in `lean/VerifyAxioms.lean`. Replace `WellFounded.fix` inside `decide`-evaluated terms with structural fuel recursion (`seqListQ`, `detListFuel`, `sumRangeFuel`), avoid `Int` decidable-linear-order instances that pull `Classical.choice`, and re-check the full export across six independent Lean kernels.
- **Consequences:**
  - *Positive:* Clean build takes `< 1s`, `leanexport` produces a manageable `336.12 MiB` NDJSON export verified across all six independent kernels, and every headline theorem is constructive (strictly `[]` or `[propext, Quot.sound]`).
  - *Trade-off:* Link 4 uses exact denominator-cleared integer 1-jets rather than Mathlib's `HasFDerivAt` on `ℝ^3`, and Link 3 leaves general prime-power quadratic Gauss sums as a documented future extension (`LIMITATIONS.md`).
