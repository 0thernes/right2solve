<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing (`CONTRIBUTING.md`)

Contributions that strengthen formal proofs, expand the SHA-256-locked errata corpus, add independent language verifiers, or identify mathematical, logical, or typographical issues are warmly welcomed.

## Standards for Contributions
1. **Zero `sorry` / `admit` / `native_decide` / `unsafe` / `partial` / custom `axiom`** in any Lean 4 module under `defaultTargets`.
2. **Constructive Six-Kernel Hygiene:** Run `python scripts/verify_lean_six_kernels.py` and confirm all exported theorems remain strictly within `[propext, Quot.sound]` (zero `Classical.choice`) and pass all 6 independent kernels plus the negative tamper check.
3. **Polyglot Differential Parity:** Any change to the Lean scanner, order-invariant model checker, Manin totient counter, finite topology verifier, holyhedron geometry checker, or SIC-POVM verifier must preserve 100% parity across Rust, Zig, C11 + x86-64 Assembly, C++20, Eshkol, and the exact Python oracle.
4. **Scholarly Tone & Citation Fidelity:** All errata notes and outreach dispatches must remain strictly collegial, evidence-based, and commit-pinned, with verified DOIs/arXiv IDs.
5. **Licensing:** Code contributions are accepted under `Apache-2.0`; documentation, datasets, and paper edits under `CC-BY-4.0`.
