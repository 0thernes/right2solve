<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR-0002: Strict Isolation of Formal, Exact Polyglot, Numerical, and Classical PRNG Layers

- **Status:** Accepted (2026-12-06)
- **Context:** Mixing IEEE-754 floating-point quantum simulations (`Moonlab WASM`, `QGTL`) or classical mixers (`quantum_rng`) with formal theorem-proving claims risks epistemic overclaiming.
- **Decision:** Enforce four explicitly labeled verification tiers across code, JSON receipts, `CLAIMS.md`, `LIMITATIONS.md`, and `paper/main.tex`:
  1. Machine-checked theorems (6 Lean 4.35.0 kernels);
  2. Exact integer polyglot parity (Safe Rust, Zig, C11+ASM, C++20, Eshkol, Python);
  3. `numerical_approximation` (Moonlab WASM, QGTL);
  4. `classical_prng_control_not_quantum_hardware` (pre-registered 64-batch paired `quantum_rng` vs `xorshift64*` null-equivalence test).
- **Consequences:** Zero ambiguity about what is formally proved vs. numerically corroborated vs. statistically tested.
