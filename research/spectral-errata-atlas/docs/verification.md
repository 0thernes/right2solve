<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Verification Architecture & Receipts (`docs/verification.md`)

## 1. Six Independent Lean 4.35.0 Kernels (`results/six_kernel_report.json`)
All `90` public theorems (`68` library + `22` Palomar targets) and all `38` `VerifyAxioms.lean` declarations passed:
1. `leanprover/lean4:v4.35.0` (`lake build`, `0.34s`)
2. `leanchecker --fresh PalomarSolution` (`142.58s`)
3. `leanchecker-paranoid --fresh PalomarSolution` (`154.90s`)
4. `con-leche --verified` over `336.12 MiB` `leanexport` NDJSON (`58,832` declarations, `33.04s`)
5. `con-ron --verified` arena-DAG Rust kernel (`58,832` declarations, `21.39s`)
6. `nanoda_bin` Rust `nanoda_lib` kernel (`60,301` declarations, `0` type errors, `119.89s`)

**Dual Live Negative Tamper Checks:**
- **T1 (`sorry` injection):** Injecting `by sorry` into a temporary copy of `PalomarSolution.lean` is immediately rejected by `VerifyAxioms.lean` (`sorryAx` detected).
- **T2 (lemma deletion):** Deleting `coeff_mul_pair_cancel` from a temporary copy of `Link3_SymMatrixTraceBias.lean` fails compilation (`rc = 1`, `49.16s`).

## 2. Nine Polyglot Verification Engines (`results/polyglot_verification_report.json`)
- **Five-way exact FNV-1a64 parity (`70b782493fb2c2c6`):** C11+NASM ASM (`0.818s`, `33,866` GF(2) ASM matrices cross-checked with `0` mismatches), C++20 (`1.761s`, `C_6, C_7` Hurwitz instability via `__int128` Bareiss), Safe Rust (`0.050s`, `#![forbid(unsafe_code)]`), Zig 0.17 (`2.755s`), and Exact Python `Fraction` (`2.614s`) all enumerate `231,592` symmetric matrices (`F_2 m<=5, F_3 m<=4, F_4 m<=3, F_5 m<=3, F_7 m<=3`) and `4,096` loopless 4-vertex digraphs (`152` Eulerian, `9` 1-regular, `6` strongly connected 1-regular) from first principles.
- **Eshkol AOT native compiler (`results/eshkol_report.txt`):** Compiled with `eshkol-run`, verifying Links 1–5 exact integer invariants (`ALL_PASS=1`, `2.792s`).
- **Tsotchke Moonlab WASM (`results/moonlab_receipt.json`, `numerical_approximation`):** Verified SHA-256 of vendored WASM, `C_4` Fourier residual `3.67e-16`, block eigenpair residuals `0.0` (`0.129s`).
- **Tsotchke QGTL C11 (`results/qgtl_receipt.json`, `numerical_approximation`):** `CP^7` geodesic distance `pi/2` error `0.0`, `C_4` Fubini–Study metric `g_tt = 1.250000 +- 1.90e-8`, `mo-172684` SPD Cholesky calibration `true` (`9.054s`).
- **Tsotchke QRNG C11 deterministic mixer (`results/qrng_receipt.json`, classical 64-bit mixer):** `120,000` randomized algebraic trials across Links 1–4 (`0` failures, `2.262s`).
