<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification Audit Trail (`docs/run-log.md`)

All entries below reflect live command executions on the current repository tree (`2026-12-06`):

| Timestamp (UTC) | Stage | Command | Key Measured Outcome |
| :--- | :--- | :--- | :--- |
| 2026-12-06 | Evidence Lock | `data/lts_evidence/errata_corpus.json` | Pinned `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319` (`110,747` files), `wiki.lefttosolve.com@bbb65165` (`1,087,530` decls), 20 verbatim Apache-2.0 fixtures SHA-256 locked. |
| 2026-12-06 | Lean 4.35.0 6-Kernel Suite | `python scripts/verify_lean_six_kernels.py` | PASS: `lake build` (`1.80s`), `VerifyAxioms.lean` (`64` theorems, `['Quot.sound', 'propext']`, **0 `Classical.choice`**, `2.06s`), `leanchecker --fresh` (`84.73s`), `leanchecker-paranoid --fresh` (`100.85s`), `leanexport` (`17,020,966` bytes, 16 roots), `nanoda_bin` (`4.25s`, strictly `[propext, Quot.sound]`), `con-leche --verified` (`1.50s`), `con-ron --verified` (`0.99s`), live negative tamper test rejected (`rc=1`). |
| 2026-12-06 | 6-Language Polyglot Parity | `python scripts/collect_polyglot_receipts.py` | PASS: Safe Rust (`0.07s`), Zig 0.17.1 (`0.04s`), ISO C11 + x86-64 GAS ASM (`0.05s`, 100k parity trials), C++20 (`0.06s`), Eshkol (`0.08s`, `ESHKOL-PASS`), Python oracle + `lts_lint_patch.py` (`0.34s`). 100% parity (`M=100k` count `12,158,603,016`; OEIS A000798 `[1,4,29,355]`; 20/20 SHA-256 verified; 7/7 `E7` Millennium fixtures caught). |
| 2026-12-06 | Live Tsotchke Quantum Suite | `python scripts/run_quantum_stack.py` | PASS: Moonlab WASM (`0.09s`, SIC err `4.996e-16`, POVM err `2.22e-16`, Bell purity `0.5`); QGTL (`0.04s`, CP1 err `4.441e-16`, CP2 err `2.22e-16`, Bloch `g_tt` err `6.862e-09`); pre-registered 64-batch QRNG vs PRNG (`0.15s`, Holm-adj `p=0.7615`, Cliff's delta `+0.1472`, `0` FO violations across `1.28M` trials). |
| 2026-12-06 | Pytest / Hypothesis / Mutation | `python -m pytest -v tests/test_all.py` | PASS: `15 passed in 4.23s` (including 4 Hypothesis property suites and 3 live mutation tests). |
| 2026-12-06 | Live Citations & Monograph PDF | `scripts/verify_citations.py` + `tectonic` | PASS: `11/11` Crossref DOIs live-verified; 11-page PDF compiled with `0` warnings, `0.00 pt` overfull/underfull hboxes; all 11 pages visually audited. |
