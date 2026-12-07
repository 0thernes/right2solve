<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Verification Run Log (`docs/run-log.md`)

Chronological audit trail of executed verification commands on `lts-spectral-errata-atlas` (v1.0.0, December 6, 2026):

| Timestamp (PST) | Command / Pipeline | Outcome | Recorded Receipt |
| :--- | :--- | :--- | :--- |
| 2026-12-06 04:10 | Full-corpus forensic scan of `lefttosolve2/open-math-agents` (`c9fb3b6d`, `110,151` Lean files, `3,099` `open_review.json`) | PASS (`0` wild exploits; `5` degenerate/golf proofs; `1` HTTP 404; `2` calibration controls valid) | `data/lts_forensic_census_c9fb3b6d.json` |
| 2026-12-06 04:52 | `python scripts/verify_lean_six_kernels.py` (Lean 4.35.0 + `VerifyAxioms.lean` + 6 independent kernels + 2 live tamper tests) | PASS (`90` public theorems, `22/22` Palomar, `38/38` zero `Classical.choice`, `6/6` kernels PASS, `2/2` tamper CAUGHT) | `results/six_kernel_report.json`, `results/lean_axioms_verbatim.txt` |
| 2026-12-06 05:18 | `python scripts/run_polyglot_stack.py` (9 polyglot engines: C11+ASM, C++20, Safe Rust, Zig 0.17, Python, Eshkol, Moonlab, QGTL, QRNG mixer) | PASS (5-way bit-exact FNV-1a64 `70b782493fb2c2c6`; `231,592` sym matrices; `4,096` digraphs; `120,000` mixer trials `0` fail) | `results/polyglot_verification_report.json`, `results/sym_matrix_bias_table.json` |
| 2026-12-06 05:38 | `python scripts/verify_citations.py` (Live Crossref DOI + MathOverflow StackExchange API verification) | PASS (`7/7` Crossref DOIs live, `5/5` MO questions live, `0` retractions; caught & fixed `macwilliams1969` DOI typo before compile) | `results/citations_verification_receipt.json` |
| 2026-12-06 06:16 | `tectonic -X compile main.tex` + clean-room `dist/arxiv_submission.tar.gz` compile + visual inspection of all 15 PDF pages | PASS (`15` pages, `0` TeX warnings, `0.00 pt` hboxes, `350,555` bytes exact clean-room PDF match) | `dist/Donahue_2026_lts_spectral_errata_atlas.pdf`, `dist/arxiv_submission.tar.gz` |
| 2026-12-06 12:08 | `python -m pytest -v tests/test_all.py` | PASS (`13/13` passed in `0.85s`) | `tests/test_all.py` |
