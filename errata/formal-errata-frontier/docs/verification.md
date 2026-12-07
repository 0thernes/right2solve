<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Multi-Kernel & Polyglot Verification Protocol (`docs/verification.md`)

## 1. Six-Kernel Lean 4.35.0 Verification (`scripts/verify_lean_six_kernels.py`)
1. `lake build` (`lean 4.35.0` primary kernel, zero Mathlib, `autoImplicit = false`, `linter.unusedVariables = true`).
2. `VerifyAxioms.lean`: audits all 64 exported theorems strictly within `[propext, Quot.sound]` (**zero `Classical.choice`**, zero `sorryAx`, zero `Lean.ofReduceBool`).
3. `leanchecker --fresh PalomarSolution`: independent C++ checker on compiled `.olean` environment.
4. `leanchecker-paranoid --fresh PalomarSolution`: independent C++ paranoid re-checker.
5. `leanexport PalomarSolution -- <16 flagship roots>` -> `nanoda_bin` (Rust kernel configured with `permitted_axioms = ["propext", "Quot.sound"]` and `unpermitted_axiom_hard_error = true`).
6. `con-leche --verified` & `con-ron --verified`: two independent formally-verified Lean 4 export checkers.
7. Live negative tamper test: injects a false `IsOrderInvariant ltsPhi := by rfl` theorem via `lean --stdin` and asserts non-zero exit code.

## 2. Six-Language Exact Polyglot Parity (`scripts/collect_polyglot_receipts.py`)
- **Safe Rust (`#![forbid(unsafe_code)]`, `#![deny(warnings)]`):** Offline FIPS 180-4 SHA-256 verification of all 20 fixtures, nested-comment + guillemet Lean 4 lexer, Manin `M=100,000` (`12,158,603,016`), exhaustive finite topologies (`[1, 4, 29, 355]`), Holyhedron 2D witness, and Qubit/Hesse SIC-POVMs.
- **Zig 0.17.1:** Exhaustive Order-Invariant FO model checking over all $n!$ linear orders ($n = 2..6$), Manin `M=100,000`, and Hesse SIC-POVM.
- **ISO C11 + x86-64 GAS Assembly (`-Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow`):** Native `gcd_u64_asm` & `orient2d_i64_asm` verified across 100,000 randomized trials + ASM Manin + ASM Holyhedron.
- **C++20 (`-Wall -Wextra -Werror`):** Independent FO model checker, exact cyclotomic $n=12$ identity, and 10,000-trial Cauchy–Schwarz purity floor.
- **Eshkol (`eshkol-run -r`):** Exact integer verifier for Qubit SIC, Hesse SIC, Manin $M=1..25$ (`p1Count(25)=800`), Holyhedron, and cyclotomic $n=12$.
- **Exact Python Oracle (`reference/naive_oracle.py`) + `scripts/lts_lint_patch.py`:** Complete differential oracle + upstream lint patch.

## 3. Automated Testing (`tests/test_all.py`)
- Falsifiable receipt checks, Hypothesis property-based tests (4 suites, 700+ generated cases), negative tests, nested-comment/guillemet zero-false-positive checks, and 3 live mutation tests (planted Lean false theorems, disguised inline MP bypass, perturbed Hesse SIC vector).
