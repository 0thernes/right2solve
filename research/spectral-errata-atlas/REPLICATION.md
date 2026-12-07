<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Replication Protocol (`REPLICATION.md`)

Any independent researcher with Lean 4.35.0, Python 3.9+, Rust, Zig 0.17+, GCC/G++, NASM, Node.js, and Tectonic can reproduce every claim in `CLAIMS.md` from a clean clone without external credentials.

## 1. Environment Prerequisites
- **Lean 4:** `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`; zero Mathlib downloads required!)
- **Optional External Lean Kernels:** `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`
- **Native Toolchains:** `rustc` / `cargo`, `zig` (0.17+), `gcc` (C11), `g++` (C++20), `nasm` (x86-64 Win64 / ELF64), `node` (WASM runner), `eshkol-run` (optional AOT compiler)
- **Python:** 3.9+ with pinned packages from `requirements-lock.txt`
- **LaTeX:** `tectonic` (v2 CLI) for zero-warning PDF reproduction

## 2. Exact Clean-Clone Verification Steps

```bash
# Step A: Zero-Mathlib Lean 4.35.0 build, VerifyAxioms.lean, 6 Lean kernels & dual live tamper checks
python scripts/verify_lean_six_kernels.py
# Expected: 90 public theorems, 22/22 Palomar matches, 38/38 zero Classical.choice, 6/6 kernels PASS, 2/2 tamper checks CAUGHT

# Step B: Compile and run all 9 polyglot verification engines
python scripts/run_polyglot_stack.py
# Expected: 5-way bit-exact FNV-1a64 digest == 70b782493fb2c2c6 across 231,592 sym matrices & 4,096 digraphs; Eshkol ALL_PASS=1; Moonlab/QGTL/QRNG PASS

# Step C: Run falsifiable, negative, Hypothesis property-based, differential, and mutation tests
python -m pytest -v tests/test_all.py
# Expected: 100% PASS, 0 failures

# Step D: Regenerate all 4 vector figures and compile paper/main.tex
python scripts/generate_figures.py
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs
# Expected: 15 pages, 0 Overfull/Underfull hboxes, 0 undefined refs/citations

# Step E: Verify verbatim README axiom block & Build Standard v1.2.0 audit
python scripts/check_readme_axioms.py
pwsh -NoProfile -File scripts/Audit-Repo.ps1 -Path .
# Expected: 100.0% Structure, 100.0% Completion, 100.0% Core

# Step F: Verify cryptographic SHA-256 manifest
python -c "import hashlib, pathlib; [print('OK' if hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==h else 'FAIL', p) for h,p in (l.split('  ',1) for l in pathlib.Path('MANIFEST.sha256').read_text().splitlines() if l.strip())]"
```

## 3. Replication Log

| Date | Replicator / Environment | Scope Executed | Result | Digest / Notes |
| :--- | :--- | :--- | :--- | :--- |
| 2026-12-06 | Alexander Stephen Donahue (Windows 11 x86-64, Lean 4.35.0, Rust, Zig 0.17, GCC/G++, NASM, Eshkol, Node, Tectonic) | Full 6-kernel Lean verification + 2 tamper tests + 9-engine polyglot stack + pytest + clean-room arXiv Tectonic compile + Build Standard audit | PASS | `70b782493fb2c2c6`; `38/38` zero `Classical.choice`; `0` TeX warnings; clean-room arXiv PDF `350,555` bytes exact match |

*Independent external replications are warmly invited — please open a GitHub issue or email `0_0@0thernes.art` with your environment details and command logs to be listed in the table above.*
