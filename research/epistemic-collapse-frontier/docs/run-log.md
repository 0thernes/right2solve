# Execution Audit Trail (`docs/run-log.md`)

Every metric in this repository is backed by an executed command and machine-readable JSON receipt on the current working tree (`2026-12-07`).

| Step | Timestamp (2026-12-07) | Command Executed | Artifact / Receipt | Verified Outcome |
|---|---|---|---|---|
| 1 | `08:38Z` | Live recon of `open-math-agents@703e2bea`, `wiki.lefttosolve.com@5886597c`, `lefttosolve.com/api/solved` | `data/lts_2026_12_07_snapshot/lts_forensic_snapshot.json` | 32 SHA-256 frozen fixtures; live `api/solved` HTTP `503` recorded honestly; 42,934 rows / 1,202,593 pts conserved |
| 2 | `09:20Z` | `python scripts/verify_lean_six_kernels.py` | `data/verification/six_kernel_report.json`, `lean/AXIOMS_VERBATIM.txt` | **6 / 6 Lean 4.35.0 kernels PASS** (`lake` `13.82s`, `leanchecker` `117.72s`, `leanchecker-paranoid` `228.38s`, `con-leche` `26.77s`, `con-ron` `28.48s`, `nanoda_bin` `168.00s`); **38 / 38** theorems, **0** `Classical.choice`, **0** `sorryAx`, **3 / 3** tamper gates rejected |
| 3 | `09:42Z` | `python scripts/run_polyglot_stack.py` | `results/polyglot_stack_report.json` | **9 / 9 stacks PASS**; unanimous 4-way FNV-1a64 **`898c7cd80bcb3456`**; C11 UBSan PASS + **6 / 6 mutants killed**; C++20 4 `static_assert`s; x86-64 ASM `658,419` triples; Moonlab/QGTL/QRNG bit-exact match |
| 4 | `09:51Z` | `uv run --no-project --with matplotlib --with numpy python scripts/generate_figures.py` | `paper/figures/fig1..fig4.{pdf,png}`, `docs/media/social-preview.png` | All 4 high-DPI (300 DPI) figures + social card generated from live JSON receipts |
| 5 | `09:58Z` | `python scripts/build_paper.py` | `results/paper_build_report.json`, `dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`, `dist/arxiv_submission.tar.gz` | PDF `284,626` B, **0 undefined refs/citations**, **0.00 pt overfull hboxes**, clean-room arXiv recompile **PASS** |
| 6 | `10:04Z` | Hardening Cycle 1: `Audit-Repo.ps1` + hygiene grep + `git apply --check` | `HARDENING_LOG.md` | Caught & fixed corrupt hunk header in `01_lint_char_literal.patch`, circular `tsa_receipt.json` self-hash bug, `repo.yaml` quote/ID misalignment, and missing Build Standard docs/CI checks |
| 7 | `10:15Z` | Hardening Cycles 2 & 3: `python scripts/verify_all.py` + `pytest -v` + `Audit-Repo.ps1` | `CHECKSUMS.sha256`, `data/MANIFEST.sha256`, `results/tsa_receipt.json` | All tests, `git apply --check`, Hypothesis property checks, checksum self-consistency, and Build Standard v1.2.0 audit **PASS** prior to clean `main` commit |
