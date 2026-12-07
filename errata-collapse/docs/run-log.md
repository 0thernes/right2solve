<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification Run Log (Audit Trail)

| Timestamp (UTC) | Phase | Command / Tool | Outcome | Key Metric |
|---|---|---|---|---|
| 2026-12-06T12:41Z | Evidence Extraction | `python3.13 scripts/extract_lts_evidence.py` | PASS | HEAD `c9fb3b6d83a4`, 47,813 proofs, 38,807 stmts, 9 SHA-256 manifest entries |
| 2026-12-06T12:53Z | Lean 4.35.0 Build | `cd lean && lake build` | PASS | 20/20 jobs, 0 errors, 0 warnings, zero Mathlib |
| 2026-12-06T12:53Z | Verbatim Axiom Audit | `lake env lean VerifyAxioms.lean > ../results/AXIOMS.txt` | PASS | 24/24 declarations within `[propext, Classical.choice, Quot.sound]`, 6 zero-axiom |
| 2026-12-06T12:59Z | 6-Kernel Replay | `lake env leanchecker --fresh` + `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` | PASS | All 6 kernels accepted (`lean4lean` 2,555 decls, `con-leche`/`con-ron` 2,558 decls, `nanoda`, `Lean paranoid`, `Lean default`), exit 0 |
| 2026-12-06T12:59Z | Native Engines (4 langs + ASM) | `cargo test`, `cargo clippy -D warnings`, `zig test`, `nasm -f win64` + `gcc -Werror`, `g++ -Werror` | PASS | 16/16 bit-for-bit oracle agreement; 30,000 ASM diff cases (0 mismatches); 625 C++20 EF games (0 mismatches) + exact `q=3` sharpness |
| 2026-12-06T13:01Z | Mutation & Pytest Suite | `python scripts/run_mutation_check.py` + `python -m pytest -v tests/test_suite.py` | PASS | 5/5 mutants killed (100%); 11/11 pytest pass including live Lean negative tamper rejections and 200 Hypothesis examples |
| 2026-12-06T13:11Z | White Paper PDF & arXiv Tarball | `tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs` | PASS | 9 pages, 0 overfull/underfull hboxes, 0 warnings, 0 missing glyphs, clean-room tarball verified, visual inspection complete |
