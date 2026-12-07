<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# System & Proof Architecture (`docs/architecture.md`)

`lts-formal-errata-frontier` is structured as four strictly separated epistemic layers so that no numerical approximation or classical script can ever enter the formal proof trust base:

```mermaid
flowchart TD
    A["Pinned LTS Corpus (open-math-agents@bbebac78, 20 SHA-256 fixtures)"] --> B["Layer 1: Zero-Mathlib Lean 4.35.0 Formalization (Links 1-7, 64 thms)"]
    B --> C["Six Independent Lean Kernels (lean, leanchecker, paranoid, nanoda_bin, con-leche, con-ron)"]
    A --> D["Layer 2: Six Polyglot Exact Engines (Rust, Zig, C11+x86-64 ASM, C++20, Eshkol, Python)"]
    D --> E["Upstream Hardening Patch (scripts/lts_lint_patch.py)"]
    B --> F["Layer 3: Numerical Quantum Cross-Checks (Moonlab WASM, QGTL)"]
    D --> G["Layer 4: Pre-Registered 64-Batch Paired Classical PRNG Control"]
    C --> H["11-Page AMS-LaTeX Monograph + Collegial Outreach Pack"]
    E --> H
    F --> H
    G --> H
```

## Module Dependency DAG (`lean/`)
- `LTSFormalErrata/OrderInvariantRepair.lean` (Link 1 — `E1`, 0 imports)
- `LTSFormalErrata/PolarityCollapse.lean` (Link 2 — `E2`, `E3`, 0 imports)
- `LTSFormalErrata/ManinRepair.lean` (Link 3 — `E4`, 0 imports)
- `LTSFormalErrata/BostTopologyRepair.lean` (Link 4 — `E5`, 0 imports)
- `LTSFormalErrata/HolyhedronRepair.lean` (Link 5 — `E6`, 0 imports)
- `LTSFormalErrata/LintAndPlaceholderSoundness.lean` (Link 6 — `E7`, `E8`, 0 imports)
- `LTSFormalErrata/QuantumAuditBridge.lean` (Link 7 — `E9`, 0 imports)
- `LTSFormalErrata/NonVacuity.lean` & `LTSFormalErrata/AdversarialTests.lean` (import Links 1–7)
- `LTSFormalErrata.lean` -> `Solution.lean` & `PalomarSolution.lean` (Comparator targets) -> `VerifyAxioms.lean`
