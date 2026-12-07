# Replication Protocol (`REPLICATION.md`)

This document specifies the exact cold-start procedure to independently reproduce every formal proof, polyglot oracle result, mutation kill, figure, and compiled PDF in `lts-causality-errata-frontier`.

## 1. Prerequisites & Pinned Toolchains
- **Lean 4:** `leanprover/lean4:v4.35.0` (pinned in `lean/lean-toolchain`).
- **Independent External Lean Kernels (optional for single-kernel check, required for 6-kernel audit):** `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`.
- **Polyglot Compilers:** Rust (`cargo`/`rustc`/`clippy`, stable 1.94+), Zig `0.17.1`, GCC/MinGW-w64 (`gcc`/`g++`), NASM, Eshkol (`eshkol-run`), Python 3.11+ (`pytest`, `matplotlib`, `numpy`, `pymupdf`, `jsonschema`).
- **LaTeX:** Tectonic v2 (`tectonic -X compile`).
- **Optional Classical Companions:** Node.js (`@tsotchke/quantum-sim` WASM 1.2.1), QGTL/QRNG C sources (outside Lean trust base).

## 2. Step-by-Step Cold-Start Reproduction

```bash
# Step 1: Lean 4.35.0 six-kernel verification + axiom audit + signature locks + tamper gate
python scripts/verify_six_kernels.py
python scripts/check_readme_axioms.py

# Step 2: Nine polyglot & classical-companion engines + 6/6 ASM/C mutation check
python scripts/run_all_oracles.py

# Step 3: Publication figures + AMS-LaTeX white paper + clean-room arXiv tarball
python scripts/generate_figures.py
python scripts/build_paper.py

# Step 4: Full pytest falsifiable/negative/property/differential/security suite
pytest tests/test_all.py -v

# Step 5: 3x1,000 hardening + Build Standard v1.2.0 audit
python scripts/harden_3x1000.py
pwsh -File scripts/Audit-Repo.ps1
```

## 3. Expected Deterministic Checkpoints
- `results/six_kernels_report.json`: `"all_passed": true`, `60` headline theorems, `unique_axioms_used: ["Quot.sound", "propext"]`, `bad_axioms: []`, `tamper_gate.rejected_with_rc: 1`.
- `results/all_oracles_summary.json`: `"all_passed": true`, all 9 engines `passed: true`, all 4 differential checks `true`.
- `results/mutation_report.json`: `6/6` mutants killed (`kill_rate_pct: 100.0`).
- `results/paper_build_report.json`: `"clean": true`, `overfull_count: 0`, `max_overfull_pt: 0.0`, `underfull_count: 0`, `undefined_refs: []`, `arxiv_clean_room_compile: true`.
- `SHA256SUMS` / `MANIFEST.sha256`: bit-exact hashes of frozen artifacts.

## 4. Replication Log

| Date | Replicator | Environment | Scope Verified | Outcome | Notes |
|---|---|---|---|---|---|
| 2026-12-07 | Alexander Stephen Donahue (author cold-start run) | Windows 11 x86-64, Lean 4.35.0, Rust 1.94, Zig 0.17.1, GCC 15.2, NASM 2.16, Eshkol, Tectonic 0.15 | Full 6-kernel Lean, 9 polyglot/companion engines, 6/6 mutation check, 9-page PDF + clean-room arXiv tarball, pytest, 3x1,000 hardening | PASS | All 60 theorems, 0 `Classical.choice`, `0.00 pt` overfull, 0 Audit-Repo failures |
