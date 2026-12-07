# Frequently Asked Questions (FAQ)

## 1. Did you resolve the open existence conjectures for `AME(10,6)`, `AME(11,3)`, `AME(8,6)`, or `AME(11,6)`?
**No.** Our `lean-bridge/` proofs completely discharge the four currently unsolved **structural reduction steps** (`R1.H2`) in Left to Solve's `OpenQuantumProblem35` reduction trees—complement symmetry (`ame_10_6_open.R1.H2`), general Frobenius Scott purity (`ame_11_3_open.R1.H2`), and discrete Heisenberg–Weyl Fourier inversion for arbitrary local dimension $d \ge 2$ (`ame_8_6_open.R1.H2` & `ame_11_6_open.R1.H2`). The parent existence questions remain genuinely open.

## 2. Are Moonlab, QGTL, QRNG, or Eshkol part of the Lean 4 proof trust base?
**No.** All 11 polyglot and quantum engines (Safe Rust, Zig, ISO C11 + UBSan, C11 Lexer Fuzzer, C11 Mutation Suite, ISO C++20 `constexpr`, x86-64 Assembly, Moonlab WASM, QGTL C11, QRNG C11, and Eshkol JIT) run strictly **outside** the Lean 4 kernel trust base as independent classical differential sanity checks. Moreover, QRNG and Moonlab's mixer use deterministic classical pseudorandom mixing—never claimed to be physical quantum randomness.

## 3. Why maintain both Lean 4.35.0 (zero Mathlib) and Lean 4.33.1 (Mathlib)?
See [ADR-0001](adr/0001-dual-lean-toolchain-isolation.md): Lean 4.35.0 zero-Mathlib allows fast, auditable six-kernel verification (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) with zero `Classical.choice` on 26/36 headline theorems, while Lean 4.33.1 compiles directly against upstream `FormalConjectures`.

## 4. Why are upstream security vulnerability details absent from this repository?
Per `lefttosolve2/open-math-agents`'s `SECURITY.md`, vulnerability details and unified patches for `tools/lint.py` / `tools/prooflen.py` are kept in a private GitHub Security Advisory draft strictly outside this public repository ([ADR-0003](adr/0003-private-disclosure-boundary.md)).

## 5. Is the companion white paper peer reviewed?
**No.** `dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf` is a working preprint (2026-12-06) accompanied by machine-verified artifacts and live Crossref-checked DOIs, clearly labeled as not peer reviewed.
