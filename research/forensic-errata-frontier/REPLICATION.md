# Independent Replication Protocol (`REPLICATION.md`)

This protocol reproduces every Lean theorem, polyglot oracle result, offline verifier exploit/patch
test, figure, and frozen PDF from a clean clone of `0thernes/right2solve`
(`research/forensic-errata-frontier/`, Build Standard `B43` and `B44`).

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.35.0` via `elan` (`lean/lean-toolchain`)
- **Python:** 3.9+ (`pytest`, `hypothesis`, `matplotlib`, `numpy`, `jsonschema`, `pyyaml`; optional `PyMuPDF` for page PNG rendering)
- **Compiled Toolchains:** `rustc` / `cargo` (1.80+), `zig` (`0.17.0`), `gcc` / `g++` (C11 & C++23), `nasm` (`2.16+`)
- **Optional:** Eshkol (`eshkol-run`), Tectonic (`tectonic -X compile --only-cached` or online TeX bundle)

## Step-by-Step Clean-Clone Reproduction

Run from `research/forensic-errata-frontier/`:

1. **Verify frozen forensic dataset checksums:**
   ```bash
   python scripts/build_manifest.py --verify
   ```
2. **Build all 163 zero-Mathlib Lean 4.35.0 theorems & audit axioms:**
   ```bash
   lake --dir lean build
   lake --dir lean env lean lean/VerifyAxioms.lean
   python scripts/check_readme_axioms.py
   ```
3. **Replay independent kernel (`leanchecker --fresh`) & live negative tamper gates:**
   ```bash
   (cd lean && lake env leanchecker --fresh LtsErrata && lake env leanchecker --fresh Solution && lake env leanchecker --fresh PalomarSolution)
   python scripts/test_lean_tamper.py
   ```
4. **Compile and cross-verify all 6 polyglot oracles (asserts 0 discrepancies):**
   ```bash
   cargo build --release --manifest-path oracles/rust-auditor/Cargo.toml
   (cd oracles/zig-audit && zig build-exe -O ReleaseFast -lc audit.zig)
   (cd oracles/c-asm-kernel && nasm -f win64 modmul_x64.asm -o modmul_x64.obj && gcc -std=c11 -O2 -Wall -Wextra -Werror oracle_c11.c modmul_x64.obj -o oracle_c11.exe)
   (cd oracles/cpp23-spectral && g++ -std=c++23 -O2 -Wall -Wextra -Werror spectral_audit.cpp -o spectral_audit.exe)
   python scripts/differential_check.py
   ```
5. **Reproduce LTS `tools/lint.py` V1 & V3 offline and verify our 66-line patch:**
   ```bash
   python scripts/reproduce_lts_verifier_bugs.py
   ```
6. **Regenerate all 4 vector figures, compile 13-page AMS-LaTeX monograph, and verify arXiv tarball:**
   ```bash
   python scripts/generate_figures.py
   (cd paper && tectonic -X compile --only-cached --outdir build --keep-intermediates --keep-logs main.tex)
   ```
7. **Run full automated pytest suite and static checks:**
   ```bash
   ruff check scripts tests
   mypy --ignore-missing-imports scripts tests
   cargo clippy --manifest-path oracles/rust-auditor/Cargo.toml --all-targets -- -D warnings
   pytest -v
   ```

## Replication Log

| Date | Replicator | Platform | Lean 4.35.0 & `leanchecker` | Oracles (Discrepancies) | Verifier PoC | `pytest` | Notes |
|---|---|---|---|---|---|---|---|
| 2026-12-06 | Alexander Stephen Donahue | Windows 11 x64 (`ReFS Dev Drive`) | PASS (131 theorems, 0 sorry, 4/4 tamper gates) | PASS (6/6 languages, 0 discrepancies) | PASS (V1 & V3 verified offline) | PASS | Initial v1.0.0 build (`E01`–`E12`, 12-page monograph). |
| 2026-12-07 | Alexander Stephen Donahue | Windows 11 x64 (`ReFS Dev Drive`) | PASS (163 theorems, 10 Palomar claims, 0 sorry, 4/4 tamper gates) | PASS (6/6 languages + Bouras A357127 `n ≤ 5000`, 0 discrepancies) | PASS (V1 & V3 verified offline) | PASS | v2.0.0 expansion (`E01`–`E14`, 48,938-row Dec 7 census, 13-page monograph, integrated into `0thernes/right2solve` `main`). |
