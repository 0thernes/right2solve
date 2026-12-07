<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Third-Party Notices and Attribution

This repository's original source code is licensed under `Apache-2.0` (`LICENSE`), and its manuscript, documentation, and original datasets are licensed under `CC-BY-4.0` (`LICENSE-DOCS`).

## Vendored MIT Libraries (`third_party/`)
The following MIT-licensed libraries by **tsotchke** are vendored strictly for Layer 3 numerical/randomized diagnostics (`results/moonlab_receipt.json`, `results/qgtl_receipt.json`, `results/qrng_receipt.json`) with full attribution and original license notices preserved:

1. **Moonlab Quantum Simulator (`third_party/moonlab/`)**
   - Source: `https://github.com/tsotchke/quantum_simulator`
   - License: MIT License (original `LICENSE` preserved in `third_party/moonlab/`).
   - Role: Layer 3 IEEE-754 `float64` `numerical_approximation` unitary shift / statevector checks.
2. **Quantum Geometric Tensor Library — QGTL (`third_party/qgtl/`)**
   - Source: `https://github.com/tsotchke/qgtl`
   - License: MIT License (original `LICENSE` preserved in `third_party/qgtl/`).
   - Role: Layer 3 IEEE-754 `float64` `numerical_approximation` Fubini–Study distance, metric tensor, and Cholesky SPD checks.
3. **Quantum RNG C Library (`third_party/quantum_rng/`)**
   - Source: `https://github.com/tsotchke/quantum_rng`
   - License: MIT License (original `LICENSE` preserved in `third_party/quantum_rng/`).
   - Role: Layer 3 classical deterministic 64-bit integer PRNG mixer for `120,000` randomized algebraic trials (explicitly **not** hardware quantum entropy).

## External Toolchains & Independent Verifiers (Not Vendored)
- **Lean 4.35.0** (`leanprover/lean4`, Apache-2.0), `leanchecker`, `leanchecker-paranoid`, `leanexport`
- **con-leche** and **con-ron** independent Rust Lean 4 kernels
- **nanoda_bin** (`nanoda_lib`, MIT/Apache-2.0) independent Rust Lean 4 kernel
- **Rust** (MIT/Apache-2.0), **Zig 0.17** (MIT), **GCC/G++ MinGW-w64** (GPL/GCC Runtime Exception), **NASM** (BSD-2-Clause), **Eshkol** (MIT), **Tectonic** (MIT), **Python** (PSF), **NumPy / Matplotlib / Pytest / Hypothesis** (BSD/MIT/MPL-2.0)

## Audited Third-Party Public Corpus (Not Committed)
- `lefttosolve2/open-math-agents` (commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`) was audited read-only in a temporary scratch workspace and is **not** committed to this repository; only original statistical census metadata (`data/lts_forensic_census_c9fb3b6d.json`) and minimal constructive errata reports (`outreach/`) are included.
