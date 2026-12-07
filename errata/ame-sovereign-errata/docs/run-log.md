# Verification Run Log (`v1.0.0`, 2026-12-06)

Every verification run below was executed directly on the local repository tree with live exit codes recorded verbatim.

| Timestamp (UTC-8) | Component / Command | Key Verified Output | Exit |
|-------------------|---------------------|---------------------|------|
| 2026-12-06 | `scripts/analyze_lts_evidence.py` | Commit `9db35619`, 47,813 proofs, 38,807 statements, 23,506 reductions (max depth 26), 229 placeholders, 9,835 reviewed (`3,099` confirmed / `2,167` flagged / `4,569` known), `/api/solved` truncated at 9,474,048 bytes | `0` |
| 2026-12-06 | `scripts/verify_six_kernels.py` | 6/6 kernels PASS (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` 58,779 decls, `con-ron --verified` 58,779 decls, `nanoda_bin` 60,254 decls); 95 theorems; 36 axioms audited; 7/7 Palomar signatures; live negative tamper rejected (`rc=1`) | `0` |
| 2026-12-06 | `scripts/verify_mathlib_bridge.py` | 8/8 Lean 4.33.1 `FormalConjectures` + Mathlib proofs PASS (`0 sorryAx`, 0 deprecation warnings) | `0` |
| 2026-12-06 | `scripts/run_polyglot_stack.py` | 11/11 engines PASS (`rust_safe`, `zig`, `iso_c11` + live `-fsanitize=undefined` UBSan, `c11_lexer_fuzzer` 100k cases / 43,708 naive desyncs / 0 char-aware failures, `c11_mutation_suite` 6/6 killed, `cpp20_constexpr`, `x86_64_asm`, `moonlab_wasm`, `qgtl_c11` 171/171 orthogonal pairs, `qrng_c11` bit-exact `first5` match, `eshkol_scheme` live `eshkol-run -r`) | `0` |
| 2026-12-06 | `scripts/verify_bib_crossref.py` | 11/11 bibliography DOIs live-verified against Crossref API (`failed: {}`) | `0` |
| 2026-12-06 | `tectonic -X compile paper/main.tex` | 11-page PDF compiled with `0.00 pt` overfull hboxes, 0 undefined refs/citations, 0 hyperref/font warnings; all 11 rendered PNG pages visually inspected | `0` |
| 2026-12-06 | `pytest -v tests/test_all.py` | All deterministic, differential, privacy-leak, and Hypothesis property-based tests PASS | `0` |
| 2026-12-06 | `scripts/harden_3x1000.py` | Cycle 1: 1,000/1,000 PASS; Cycle 2: 1,000/1,000 PASS; Cycle 3: 1,000/1,000 PASS (0 remaining findings across all 10 taxonomy classes) | `0` |
| 2026-12-06 | `scripts/verify_all.py` | `{"master_verify_all_passed": true}` | `0` |
