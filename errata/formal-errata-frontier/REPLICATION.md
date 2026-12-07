<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Independent Replication Protocol (`REPLICATION.md`)

Any researcher can replicate every theorem, polyglot parity check, quantum cross-check, statistical control, and PDF figure from a clean clone without network access (except optional live Crossref DOI re-checking).

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.35.0` via `elan` (includes `lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `nanoda_bin`, `con-leche`, `con-ron`). Zero Mathlib download required!
- **Compiled Toolchains:** Rust `>= 1.85` (`cargo`, 0 crates.io dependencies), Zig `0.17.x` (`zig`, `zig cc`, `zig c++`), Node.js `>= 20`, Python `>= 3.9` (`pytest`, `hypothesis`, `matplotlib`, `numpy`), Eshkol `v1.3.6` (`eshkol-run -r`), Tectonic (`tectonic`).

## Exact Step-by-Step Commands
```bash
# Step 1: Lean 4.35.0 6-kernel verification + zero-choice axiom audit + tamper test
python scripts/verify_lean_six_kernels.py

# Step 2: 6-language compiled/executed polyglot parity + upstream lint patch
python scripts/collect_polyglot_receipts.py

# Step 3: Live Moonlab WASM, QGTL differential geometry, & 64-batch QRNG control
python scripts/run_quantum_stack.py

# Step 4: Pytest + Hypothesis property tests + negative + mutation tests + axiom sync
python -m pytest -v tests/test_all.py
python scripts/check_readme_axioms.py

# Step 5: Regenerate vector figures & compile monograph PDF (0 warnings)
python scripts/generate_figures.py
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates
```

## Replication Log
| Date | Replicator | Platform & Toolchains | Outcome | Notes |
| :--- | :--- | :--- | :--- | :--- |
| 2026-12-06 | Alexander Stephen Donahue | Windows 11 x86-64; Lean 4.35.0, Rust 1.94.1, Zig 0.17.1, Eshkol 1.3.6, Node.js, Python 3.9, Tectonic | PASS | All 6 Lean kernels (`0` `Classical.choice`, 64 thms), 6 polyglot engines, Moonlab/QGTL/QRNG, 15/15 pytest, 0 TeX warnings. |
