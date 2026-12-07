<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Replication Protocol

This protocol enables any independent verifier to reproduce every formal proof, six-kernel replay, five-language differential check, mutation test, and PDF compilation from a clean clone.

## Required Toolchains (Pinned)
- **Lean 4:** `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`; zero external Lean packages in `lean/lake-manifest.json`)
- **Rust:** `rustc >= 1.85` / `cargo` (tested with `rustc 1.94.1`, `engines/rust/Cargo.lock` committed)
- **Zig:** `zig 0.17.0` (standard library + libc only)
- **C / C++ / NASM:** `gcc` / `g++` (C11 / C++20, tested with MinGW-W64 GCC 16.1.0), `nasm >= 2.16`
- **Python:** Python 3.9--3.13 with `pytest` and `hypothesis` (`requirements-dev.txt`)
- **LaTeX (optional for PDF rebuild):** `tectonic` (or XeLaTeX + BibTeX)

## Step-by-Step Clean-Clone Reproduction
1. **Verify data checksums:** `sha256sum -c data/MANIFEST.sha256` (or `python -m pytest tests/test_suite.py -k manifest`).
2. **Clean Lean 4.35.0 build & 6-kernel replay:**
   ```bash
   cd lean && rm -rf .lake && lake build
   lake env lean VerifyAxioms.lean
   lake env leanchecker --fresh Solution
   lake comparator --config comparator.json --paranoid   # Linux (bwrap); add --inadvisably-no-sandbox on Windows
   ```
3. **Compile & execute all 4 native engines:** Run `just engines` (or the 4 commands in `README.md`).
4. **Run full differential, property, negative tamper, and mutation suite:**
   ```bash
   python -m pytest -v tests/test_suite.py
   python scripts/run_mutation_check.py
   python scripts/check_readme_axioms.py
   ```
5. **Rebuild white paper PDF & clean-room arXiv tarball:**
   ```bash
   cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
   ```

## Replication Log

| Date (UTC) | Replicator | Environment | Result | Notes |
|---|---|---|---|---|
| 2026-12-06 | Alexander Stephen Donahue (author clean run) | Windows 11 x86-64, Lean 4.35.0, Rust 1.94.1, Zig 0.17.0, GCC 16.1.0, NASM 2.16.03, Python 3.9/3.13, Tectonic | PASS | All 6 Lean kernels accepted; 11/11 pytest; 5/5 mutants killed; 30,000 ASM differential checks; 0-warning 9-page PDF |
