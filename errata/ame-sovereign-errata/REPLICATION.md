# REPLICATION.md — Clean-Room End-to-End Reproduction Guide

## Prerequisites (Exact Tested Toolchains on Windows x86-64)
- **Lean 4.35.0** (`leanprover/lean4:v4.35.0`) + external kernels (`leanchecker`, `con-leche`, `con-ron`, `nanoda_bin`)
- **Lean 4.33.1** (`leanprover/lean4:v4.33.1`) + prebuilt `google-deepmind/formal-conjectures` checkout (for `lean-bridge/`)
- **Rust** `1.94.1` (`cargo`, `clippy`), **Zig** `0.17.0` (`zig`, `zig cc`, `zig c++`)
- **Node.js** `v25.8.2` (for Moonlab WASM), **Eshkol** `v1.3.6-evolve` (`eshkol-run -r`)
- **Python** `3.9+` / `3.13` with `pytest`, `matplotlib`, `PyMuPDF (fitz)`
- **Tectonic** `0.17.0` (for `paper/main.tex`)

## One-Command Full Verification
```powershell
python3.13 scripts/verify_all.py
```

## Step-by-Step Verification
1. **Six-Kernel Zero-Mathlib Sovereign Core:**
   ```powershell
   python3.13 scripts/verify_six_kernels.py
   ```
   Confirms `lake build --wfail`, `VerifyAxioms.lean` (36 theorems), Palomar signature match (7/7), live negative tamper rejection, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`.
2. **Lean 4.33.1 Mathlib + `FormalConjectures` Bridge (All 8 Files):**
   ```powershell
   python3.13 scripts/verify_mathlib_bridge.py
   ```
   Compiles all 4 `OpenQuantumProblem35` `R1.H2` proofs + 5 non-degenerate errata repairs with zero `sorryAx`.
3. **Eleven-Engine Classical Polyglot & Quantum Stack:**
   ```powershell
   cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release && cd ..
   python3.13 scripts/run_polyglot_stack.py
   ```
   Verifies Safe Rust, Zig, ISO C11, C11 100k Lexer Fuzzer, C11 Mutation Suite (6/6 killed), C++20 `constexpr`, x86-64 Assembly, Moonlab WASM, QGTL C11, QRNG C11 (bit-exact `first5` match), and Eshkol JIT.
4. **Pytest Differential & Privacy-Leak Suite:**
   ```powershell
   pytest -v tests/test_all.py
   ```
5. **Figures, Crossref Citations, and White Paper:**
   ```powershell
   python scripts/generate_figures.py
   python3.13 scripts/verify_bib_crossref.py
   cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
   ```
6. **3 x 1,000 Hardening Cycles:**
   ```powershell
   python3.13 scripts/harden_3x1000.py
   ```

## Replication Log

| Date | Replicator | Environment | Scope Verified | Result |
|------|------------|-------------|----------------|--------|
| 2026-12-06 | Alexander Stephen Donahue (author clean-room run) | Windows x86-64, Lean 4.35.0 + 4.33.1, Rust 1.94.1, Zig 0.17.0, Node v25.8.2, Eshkol 1.3.6, Tectonic 0.17.0 | 6-kernel Lean core, 8/8 Mathlib bridge, 11/11 polyglot stack (+ UBSan), 10/10 pytest + Hypothesis, 3x1,000 hardening, 11-page PDF | PASS (all reports green; third-party independent replication welcome via issue/PR) |
