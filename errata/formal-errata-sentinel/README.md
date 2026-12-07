# Formal Errata Sentinel

Machine-checked lexical soundness proofs, exact digraph block-Laplacian stability discoveries (`n <= 5` census), quadratic-reciprocity dichotomies, and non-degenerate resolutions for commit-pinned errata in automated theorem-proving registries.

[![License: Apache-2.0](https://img.shields.io/badge/code%20license-Apache--2.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/docs%20license-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-v4.35.0%20(zero%20Mathlib)-0072B2.svg)](lean/lean-toolchain)
[![Axioms: Zero Classical.choice](https://img.shields.io/badge/axioms-zero%20Classical.choice-009E73.svg)](lean/AXIOMS_VERBATIM.txt)
[![Maintenance Status: Active](https://img.shields.io/badge/repostatus-active-brightgreen.svg)](#maintenance-status)

> **Preprint Notice:** The accompanying 12-page AMS-LaTeX monograph ([`dist/Donahue_2026_Formal_Errata_Sentinel.pdf`](dist/Donahue_2026_Formal_Errata_Sentinel.pdf)) is an independent research preprint (v1.0.0, December 2026) and has **not** undergone formal journal peer review. This project retires `0 / 1,900` Mega-Atlas benchmark problems; all claims are explicitly separated into kernel-checked Lean 4 theorems, exact native integer/rational computations, and commit-pinned empirical registry measurements (`2026-12-06T11:27:24Z`, commit `bbb65165`).

![ERR-01 Lexical Desynchronization Automaton and 6-Language Verified Architecture](paper/figures/fig4_lexer_desync_architecture.png)

## Quickstart

Clone and verify all six engines (Lean 4.35.0, Safe Rust, Zig 0.17, ISO C11 + x86-64 ASM, ISO C++20 + x86-64 ASM, and Python exact `Fraction`) from a clean checkout:

```bash
# 1. Machine-checked Lean 4.35.0 build (zero Mathlib, zero Classical.choice) + leanchecker
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh FormalErrataSentinel && lake env leanchecker --fresh Solution && cd ..

# 2. Build & run the Safe Rust exhaustive n=2..5 Cauchy-Sturm census (1,048,576 5-vertex digraphs)
cd native/rust-sentinel && RUSTFLAGS="-D warnings" cargo build --release && ./target/release/formal-errata-sentinel --out ../../data/digraph_n5_census.json && cd ../..

# 3. Run 6-way bit-exact differential cross-check, negative tamper probes, and pytest suite
python scripts/verify_oracle.py
python -m pytest -v
python scripts/check_readme_axioms.py
```

Or run the unified one-word task runner (`just reproduce` / `just all`).

## Usage Examples

- **Inspect non-monotone chord-girth stabilization at $n = 5$ (`mo-107437`):**
  ```bash
  python examples/verify_digraph_demo.py
  ```
- **Run live negative tamper tests against the Lean 4.35.0 kernel:**
  ```bash
  python scripts/test_lean_negative_tamper.py
  ```
- **Recompile the 12-page monograph (`0.00 pt` hboxes) via Tectonic:**
  ```bash
  cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
  ```
- **Run the Build Standard v1.2.0 90-item repository audit:**
  ```powershell
  pwsh -File scripts/Audit-Repo.ps1 -Path .
  ```

## Headline Verified Results

1. **Lexical Soundness (`ERR-01` / `ERR-02`, CVD via `SECURITY.md`):** Formalized `tools/lint.py#L184-L225` (`ltsStripComments`) and patched 6-state automaton (`fixedStripComments`) in Lean 4.35.0, proving universal payload erasure by the unpatched lexer and verbatim preservation by the patched lexer, verified across `10,000` Rust fuzz cases and a hand-written Win64/SysV x86-64 Assembly trigger scanner (`native/asm-kernel/lexer_scan.S`).
2. **Digraph Block-Laplacian Phase Transition, Transpose Isospectrality & Chord-Girth Stabilization (`mo-107437`, `ERR-03`):** Proved the exact algebraic Hurwitz sign law on directed cycles $C_k$ ($N_{\mathrm{LHP}}(C_k) = 2\lfloor(k-1)/4\rfloor$, sharp threshold $k = 5$), restored the exact $C_4$ eigenpair $M(C_4)v = +iv$ and integer $C_6$ open-LHP proof, proved exact block-similarity transpose isospectrality $\det(\lambda I_{2n} - M(A^T)) = \det(\lambda I_{2n} - M(A))$ for every digraph $A$, and executed the first exact Cauchy-Sturm-Hermite-Biehler census over all `1,048,576` 5-vertex simple digraphs (`565,080` strongly connected, `5,048` $S_5$ classes): exactly `264` (`3` $S_5$ classes: $C_5$, girth-4 chord $C_5+(0\to 2)$, girth-2 chord $C_5+(0\to 4)$) are open-LHP unstable, while the girth-3 chord $C_5+(0\to 3)$ and every $\ge 7$-edge strongly connected 5-vertex digraph are strictly RHP-stable.
3. **Finite-Field Symmetric Trace-Rank Dichotomy (`mo-298064`, `ERR-05`):** Proved the First Supplement to Quadratic Reciprocity constructively (zero Mathlib, zero `Classical.choice`) via free $C_4$-orbits, giving a universal $2\times 2$ refutation for all primes $p \equiv 3 \pmod 4$, full dichotomy across all 26 primes $p \le 101$, and universal $3\times 3$ rank-1 failure $|S_0(3,1,\mathbb{F}_p)| = p^2 - 1 < p^2 = |S_1(3,1,\mathbb{F}_p)|$ for $p \in \{2,3,5\}$.
4. **Non-Degenerate Resolvers (`ERR-04`, `ERR-06`–`ERR-12`):** Machine-checked non-degenerate period-3 determinants for `mo-217457`, smooth non-constant $\rho(x,y,z) = 1 + x^2$ orthogonal witness for `mo-331165`, zero-axiom vacuity proofs for $5/6$ defective pending Wikipedia solves (`594` pts), and stratified `arxiv-*` audit (`71.05%` lemma-farming rate, 95% Wilson CI `[55.24%, 83.00%]`).

## Verbatim Lean 4.35.0 `#print axioms` Audit

Checked programmatically against [`lean/AXIOMS_VERBATIM.txt`](lean/AXIOMS_VERBATIM.txt) by `scripts/check_readme_axioms.py`. Every single one of the **48 exported declarations** depends strictly on a subset of `[propext, Quot.sound]` with **zero `Classical.choice`**, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms:

```text
'FormalErrataSentinel.lts_desync_erases_arbitrary_payload' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.fixed_lexer_preserves_arbitrary_payload' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.concrete_axiom_desync_witness' depends on axioms: [propext]
'FormalErrataSentinel.concrete_quote_char_fixed' depends on axioms: [propext]
'FormalErrataSentinel.hilbert12_stub_unconditionally_true' does not depend on any axioms
'FormalErrataSentinel.final_state_stub_unconditionally_false' does not depend on any axioms
'FormalErrataSentinel.bost_functor_stub_unconditionally_false' does not depend on any axioms
'FormalErrataSentinel.cycle_hurwitz_sign_law' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.cycle_unstable_count_formula' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.cycle_lhp_threshold' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.c4_exact_imaginary_eigenpair' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.c6_annihilates_quartic' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.c6_quartic_strictly_positive' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.c6_quartic_forces_negative_real_part' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.blockS_and_sigma_invertible' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.transpose_block_similarity_identity' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.c4r_first_order_shift_exact' depends on axioms: [propext]
'FormalErrataSentinel.prime_dvd_mul' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.no_sqrt_neg_one_of_prime_mod4_3' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.sum_two_sq_zero_mod_prime_3_mod_4' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.sym2Count_trace0_rank1_eq_zero' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.sym2Count_nonzero_rank1_ge_two' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.mo298064_all_primes_3_mod_4' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.mo298064_exact_dichotomy_primes_le_7' does not depend on any axioms
'FormalErrataSentinel.mo298064_universal_every_prime_fails' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.mo298064_m3_exact_p2_p3' does not depend on any axioms
'FormalErrataSentinel.mo217457_exact_determinants' depends on axioms: [propext]
'FormalErrataSentinel.mo217457_nondegenerate_strict_refutation' depends on axioms: [propext]
'FormalErrataSentinel.mo331165_nonconstant_orthogonal_refutation' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.holyhedron_precedence_bug_all_n' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.manin_dimension_guard' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.lts_ledger_2026_12_06_conservation' does not depend on any axioms
'FormalErrataSentinel.nonvacuity_plain_code_axiom' depends on axioms: [propext]
'FormalErrataSentinel.nonvacuity_prime_3_mod_4' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.nonvacuity_c6_factorization' does not depend on any axioms
'FormalErrataSentinel.nonvacuity_cycle_hurwitz_trichotomy' does not depend on any axioms
'FormalErrataSentinel.adv_p5_reverses_rank1_and_fails_rank2' does not depend on any axioms
'FormalErrataSentinel.adv_p2_rank2_equality' does not depend on any axioms
'FormalErrataSentinel.adv_c4_boundary_not_open_lhp' does not depend on any axioms
'FormalErrataSentinel.adv_c6_quartic_vanishes_at_origin' does not depend on any axioms
'FormalErrataSentinel.adv_premature_close_exposes_payload' depends on axioms: [propext]
'FormalErrataSentinel.adv_holyhedron_n1_no_divergence' does not depend on any axioms
'FormalErrataSentinel.Palomar.p01_lexer_desync_and_fixed_soundness' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.Palomar.p02_prop_field_and_functor_vacuity' does not depend on any axioms
'FormalErrataSentinel.Palomar.p03_mo107437_cycle_hurwitz_and_open_lhp' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.Palomar.p04_mo298064_all_primes_3_mod_4_and_dichotomy' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.Palomar.p05_nondegenerate_errata_resolvers' depends on axioms: [propext, Quot.sound]
'FormalErrataSentinel.Palomar.p06_lts_2026_12_06_ledger_conservation' does not depend on any axioms
```

## Maintenance Status

- **status:** active (v1.0.0, December 2026).
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
- **Licensing:** Code and Lean proofs under [`Apache-2.0`](LICENSE); manuscripts, PDFs, datasets, figures, and outreach under [`CC-BY-4.0`](LICENSE-DOCS).
