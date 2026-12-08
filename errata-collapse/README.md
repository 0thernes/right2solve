<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# lts-errata-collapse-suite

Machine-checked formal errata (E1--E8) for LeftToSolve (`lefttosolve2/open-math-agents` commit `c9fb3b6d83a4`) and a constructive zero-Mathlib Lean 4.35.0 proof of the Order-Invariant First-Order Collapse Theorem on treewidth-0 colored graphs (plus sharp $\mathbb{Z}^n$ pivot triangulation for E8), independently verified across six Lean kernels and five native/scripting languages. Published under [`0thernes/right2solve`](https://github.com/0thernes/right2solve) (`errata-collapse/`).

![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_zero--Mathlib-blue)
![6-Kernel Verified](https://img.shields.io/badge/kernels-6%2F6_accepted-brightgreen)
![License Code](https://img.shields.io/badge/code-Apache--2.0-blue)
![License Docs](https://img.shields.io/badge/docs%20%26%20paper-CC--BY--4.0-lightgrey)
![Status](https://img.shields.io/badge/status-active-brightgreen)

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`)
- **Preprint (v1.0.0, Not Peer Reviewed):** [`dist/Donahue_2026_lts_errata_collapse.pdf`](dist/Donahue_2026_lts_errata_collapse.pdf) · Clean-room arXiv source tarball: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Maintenance status:** `status: active` (Build Standard v1.2.0 compliant)
- **Responsible Disclosure Note:** Per `lefttosolve2/open-math-agents/SECURITY.md`, this public repository contains *only* mathematical statement-fidelity errata (E1--E7) and positive theorems. Any verifier/checker soundness issues are handled exclusively via private coordinated vulnerability disclosure.

## Five-Second Formal Proof Verification (`#print axioms` + 6 Kernels)

All 37 headline declarations in `lean/` compile with zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`, and Palomar `module` headers (6 zero-axiom, 26 zero-`Classical.choice`, 0 forbidden). All 11 challenge theorems in `lean/Challenge.lean` are accepted against `lean/Solution.lean` by **all six bundled Lean 4.35.0 kernels** (`Lean paranoid`, `lean4lean` 2,727 decls, `nanoda`, `con-leche --verified` 2,730 decls, `con-ron --verified` 2,730 decls, `Lean default`) via `lake comparator --paranoid`. See [`SCOREBOARD.md`](SCOREBOARD.md) for the live deterministic verification ledger.

Verbatim output of `lake env lean VerifyAxioms.lean` (frozen in [`results/AXIOMS.txt`](results/AXIOMS.txt) and drift-checked by `scripts/check_readme_axioms.py`):

```text
'LTSErrataCollapse.E1.e1_phantom_predicate_vacuity' does not depend on any axioms
'LTSErrataCollapse.E1.e1_vacuous_on_empty_type' does not depend on any axioms
'LTSErrataCollapse.E1.e1_semantic_predicate_nonvacuous' does not depend on any axioms
'LTSErrataCollapse.E2.e2_universal_model_refutable' does not depend on any axioms
'LTSErrataCollapse.E2.e2_refutable_even_for_trivial_target' does not depend on any axioms
'LTSErrataCollapse.E3.indiscrete_bool_not_t2' does not depend on any axioms
'LTSErrataCollapse.E3.indiscrete_bool_contractible' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E3.no_injective_addhom_z2_to_z' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E3.e3_bost_indiscrete_degeneracy' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E4.e4_p1_zero_unique' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E4.e4_manin_n1_degenerate_boundary' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E4.e4_repaired_n_ge_2_infinite_points' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E5.e5_buggy_polygon_impossible' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E5.e5_holyhedron_precedence_and_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.E6.e6_universal_shadowing_collapse' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E6.e6_lean4_letI_shadowing_demo' depends on axioms: [propext]
'LTSErrataCollapse.E6.e6_phiLTS_not_order_invariant' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E6.e6_phiLTS_not_unordered_definable' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.IntLinAlg.exists_nonzero_int_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.E8.e8_empty_subset_vacuous_zero_pivots' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_singleton_vacuous_zero_pivots' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_open_halfline_one_pivot_injective' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_global_1d_one_pivot_fails' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_global_nd_n_plus_one_pivots_injective' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_global_nd_le_n_pivots_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.E8.e8_exact_global_triangulation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.E8.e8_dim0_zero_pivots_injective' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.E8.e8_pivot_triangulation_erratum_and_repair' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.EF.ef_formula_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.EF.ef_sentence_threshold_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.Collapse.order_invariant_collapse_tw0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.Collapse.order_invariant_collapse_tw0_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSErrataCollapse.Collapse.hasOrderPair_isOrderInvariant' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.Collapse.hasOrderPair_compiled_separates_1_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSErrataCollapse.Sharpness.hasAtLeastPow2Sub1_qrank' depends on axioms: [propext, Quot.sound]
'LTSErrataCollapse.Sharpness.hasAtLeastPow2Sub1_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSErrataCollapse.Sharpness.ef_threshold_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Quickstart

Clone the repository and reproduce the complete Lean 4.35.0 formal build, verbatim axiom check, 5-language differential oracle suite, mutation tests, and pytest suite:

```bash
# 1. Build and replay zero-Mathlib Lean 4.35.0 formal proofs
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
# On Linux (with bwrap): lake comparator --config comparator.json --paranoid
# On Windows (no bwrap): lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
cd ..

# 2. Build & test all 4 native engines (Rust, Zig, ISO C11 + x86-64 NASM ASM, C++20)
cd engines/rust && cargo test && cargo clippy --all-targets -- -D warnings && cargo build --release && cd ../..
zig test engines/zig/src/main.zig
zig build-exe engines/zig/src/main.zig -lc -O ReleaseSafe -femit-bin=engines/zig/zig-out/bin/zig_oracle
nasm -f win64 engines/c_asm/src/ef_kernel_win64.asm -o engines/c_asm/build/ef_kernel_win64.obj
gcc -std=c11 -O2 -Wall -Wextra -Werror engines/c_asm/src/c_oracle.c engines/c_asm/build/ef_kernel_win64.obj -o engines/c_asm/build/c_oracle
g++ -std=c++20 -O2 -Wall -Wextra -Werror engines/cpp/src/cpp_oracle.cpp -o engines/cpp/build/cpp_oracle

# 3. Run Python differential, Hypothesis property, negative tamper, and mutation tests
python -m pytest -v tests/test_suite.py
python scripts/run_mutation_check.py
python scripts/check_readme_axioms.py
```

Or run `just reproduce` if `just` is installed (see [`REPLICATION.md`](REPLICATION.md)).

## Usage Examples

Run the end-to-end multi-engine demonstration and cross-check script:

```bash
python examples/run_demo.py
```

Execute individual native differential oracles directly:

```bash
./engines/rust/target/release/lts-errata-oracle --verify-json
./engines/zig/zig-out/bin/zig_oracle
./engines/c_asm/build/c_oracle
./engines/cpp/build/cpp_oracle
python scripts/oracle_py.py
```

## Summary of Results

| Track | Artifact | Verified Result |
|---|---|---|
| Corpus Census (`c9fb3b6d83a4`) | `data/lts_corpus_census.json` | 47,813 Lean proofs (28,460 direct + 19,353 steps), 38,807 statements, 23,506 reductions; 1,786 / 2,167 flagged problems still on `main`; `audit_solved.txt` covers 560 lines (1.17%); `mo-172723` review contradiction (E7) |
| Formal Errata E1--E6, E8 | `lean/LTSErrataCollapse/*Erratum.lean` | 7 unflagged live-`solved` problems machine-checked across 6 Lean kernels: phantom `Prop` record (E1), unconstrained model (E2), non-T2/rank degeneracy (E3), missing `n >= 2` guard (E4), precedence bug `j + 1 % n != i` + `n = 3, 4` repair (E5), compound `letI` shadowing (E6), and zero-prior-issue unconstrained subset / uncoupled metric on `mo-476567` + sharp `Z^n` triangulation theorem (E8) |
| Positive Frontier Chain | `lean/LTSErrataCollapse/{FOLanguage,EhrenfeuchtFraisse,ThresholdNormalForm,ThresholdSharpness,IntegerKernel}.lean` | Full constructive Order-Invariant FO Collapse Theorem for treewidth `k = 0` (`order_invariant_collapse_tw0` + executable compiler `compileToUnordered`), infinite-family exact `(2^q - 1)` sharpness (`ef_threshold_sharp` for all `q >= 1`), and arbitrary-dimension exact global `Z^n` triangulation iff theorem (`e8_exact_global_triangulation_iff` via fraction-free integer Gaussian elimination `exists_nonzero_int_kernel`), 6/6 kernels accepted |
| 5-Language Differential Oracles | `engines/{rust,zig,c_asm,cpp}`, `scripts/oracle_py.py` | 16/16 exact bit-for-bit match; 30,000 live x86-64 NASM ASM vs. C11 tests (0 mismatches); 625 C++20 minimax `q = 2` EF games (0 mismatches) + exact `q = 3` sharpness (`6` vs. `7` false, `7` vs. `8` true); 5/5 mutants killed |
| White Paper | `paper/main.tex` -> `dist/Donahue_2026_lts_errata_collapse.pdf` | 9-page AMS-LaTeX preprint compiled with Tectonic: 0 overfull/underfull hboxes, 0 warnings, 0 missing glyphs, clean-room arXiv tarball verified |

## License

- Software source code (`lean/`, `engines/`, `scripts/`, `tests/`): **Apache-2.0** ([`LICENSE`](LICENSE)).
- Manuscripts, PDFs, documentation, outreach drafts, and evidence datasets (`paper/`, `dist/`, `docs/`, `data/`, `outreach/`): **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
