<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Falsifiability Protocol (`FALSIFIABILITY.md`)

Every headline claim in `lts-formal-errata-frontier` is engineered to be **immediately falsifiable** by any third party offline:

1. **Lean 4.35.0 Six-Kernel Falsification:**
   - Run `python scripts/verify_lean_six_kernels.py`.
   - Any failure of `lake build`, `VerifyAxioms.lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin`, `con-leche --verified`, or `con-ron --verified`, OR any appearance of `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or custom axioms immediately refutes our formal claims (`C02`–`C08`, `C11`).
   - Planted false theorem injection (`test_mutation_lean_kernel_rejects_planted_false_theorems`) proves the checker actually rejects false claims.
2. **Evidence Provenance Falsification:**
   - Re-download any file listed in `data/lts_evidence/errata_corpus.json` from `https://github.com/lefttosolve2/open-math-agents/blob/bbebac7841fa8e91f9b06d5bbee40d0da6b72319/<repo_path>` and compare SHA-256 against `data/lts_evidence/fixtures/*.lean`. Any byte mismatch refutes `C01`.
3. **Six-Language Differential Parity Falsification:**
   - Run `python scripts/collect_polyglot_receipts.py`. Any discrepancy among Safe Rust, Zig 0.17.1, ISO C11 + x86-64 GAS Assembly, C++20, Eshkol, and the exact Python oracle refutes `C04`–`C08`.
4. **Numerical & Statistical Falsification:**
   - Run `python scripts/run_quantum_stack.py`. Any Moonlab fidelity/POVM error $\ge 10^{-12}$, QGTL geodesic error $\ge 10^{-12}$, or QRNG/PRNG FO stress violation $> 0$ refutes `C09`–`C10`.
5. **Citation & Typesetting Falsification:**
   - Run `python scripts/verify_citations.py` and compile `paper/main.tex` with Tectonic. Any broken DOI or non-zero TeX warning/hbox overflow refutes `C12`.
