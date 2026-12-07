# Formal Errata, Constructive Repairs, and Absolutely Maximally Entangled Reduction Proofs for Collaborative Lean 4 Proof Corpora

[![License: Apache-2.0](https://img.shields.io/badge/Code-Apache%202.0-blue.svg)](LICENSE)
[![License: CC-BY-4.0](https://img.shields.io/badge/Manuscript%20%26%20Docs-CC%20BY%204.0-lightgrey.svg)](LICENSE-DOCS)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Lean 4.35.0](https://img.shields.io/badge/Lean%20Core-4.35.0%20(6%20Kernels)-brightgreen.svg)](results/six_kernels_report.json)
[![Lean 4.33.1 Bridge](https://img.shields.io/badge/FormalConjectures%20Bridge-8%2F8%20PASS-brightgreen.svg)](results/mathlib_bridge_report.json)
[![Polyglot Stack](https://img.shields.io/badge/Differential%20Stack-11%2F11%20PASS-brightgreen.svg)](results/polyglot_stack_report.json)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Email:** `0_0@0thernes.art` · **Web:** [https://0thernes.art](https://0thernes.art)
**Manuscript (Working Preprint — Not Peer Reviewed):** [`dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf`](dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf)

---

## Overview

This repository provides a reproducible, commit-pinned three-site forensic errata audit of the **Left to Solve (LTS)** ecosystem (`lefttosolve.com`, `wiki.lefttosolve.com`, and `github.com/lefttosolve2/open-math-agents` at commit `9db35619ffed296f7d6feac02667428f597e31d8`, 2026-12-06), paired with complete machine-checked non-degenerate repairs, strictly stronger mathematical theorems, and formal proofs discharging all four currently unsolved `OpenQuantumProblem35` `R1.H2` reduction steps:

1. **Three-Site Forensic Corpus Audit (`data/lts_audit_metrics.json`):**
   - `47,813` proof files, `38,807` statement files, `23,506` reduction files (chain depth up to `26`), `229` placeholder entries, and `9,835` reviewed entries in `content/open_review.json` (`3,099` confirmed [31.5%], `2,167` flagged for statement defects [22.0%], `4,569` known [46.5%]).
   - Documents post-review shortest-proof overwrites replacing reviewed proofs with degenerate witnesses (`mo-107437`, `oeis-a357127`, `mo-217457`, `mo-463783`), `/api/solved` truncation at `9,474,048` bytes, broken `/papers` 404 link, and `wiki.lefttosolve.com` flagged-status contamination.
2. **Zero-Mathlib Lean 4.35.0 Sovereign Core (`lean/LTSAudit/`, 95 theorems across 14 files, 6 Independent Kernels):**
   - `MO-107437`: Non-degenerate strongly connected loop-free directed 4-cycle `C_4` (`M(C_4) v = i v`) **plus** exact zero-`Classical.choice` Routh–Hurwitz spectral phase-transition theorem for all directed cycles `C_n` (`n >= 2`).
   - `MO-298064`: Infinite non-degenerate `2 x 2` rank-1 counterexample family for every prime `p ≡ 3 (mod 4)` (`|S_0| = 0 < p + 1 = |S_a|`), plus exact finite inversions over `F_2, F_3, F_5`.
   - `OEIS A357127`: **Universal proof of Bouras Conjecture 1** (`n >= 2`), universal sum identity `n + m + 1 = p`, exact GCD obstruction formula `gcd(n^2+n+1, m^2+m+1) = p * gcd((n^2+n+1)/p, m - n)`, and minimal non-degenerate Conjecture 2 refutation `(35, 61)` (`a = 97, gcd = 1261 = 97 * 13`; `206` non-degenerate counterexamples over `n <= 5000`).
   - `MO-331165`: Non-degenerate smooth witness `rho = e^x, v = (0, e^-x, 0)` with `grad rho != 0` and `v ⊥ grad rho` everywhere.
   - `MO-217457`: Strictly non-degenerate symmetric joint PMF `P(0,0,0) = 1/4, P(1,1,1) = 3/4` yielding exact period-3 integer determinant sequences `D_1 = [1, 16, 10, ...]` and `D_2 = [-7, -1, -16, -10, ...]`.
   - `OpenQuantumProblem35` (`AME(6, 2)`): Zero-`Classical.choice` general scaled Scott purity Frobenius identity & equality theorem plus constructive certification of the 6-qubit 5-wheel graph state `|W_5>` (all 20 balanced 3-qubit cuts, exact scaled purity `512`, all 693 weight-1..3 Pauli expectations vanishing).
   - Abstract Lean 4 character-literal lexer DFA soundness (`naiveStripAux` vs `charAwareStripAux`).
3. **Lean 4.33.1 Mathlib + `FormalConjectures` Bridge (`lean-bridge/`, 8/8 PASS, 0 `sorryAx`):**
   - Proves all 4 currently unsolved `OpenQuantumProblem35` `R1.H2` reduction steps: `ame_10_6_open.R1.H2`, `ame_11_3_open.R1.H2`, `ame_8_6_open.R1.H2`, and `ame_11_6_open.R1.H2` *(note: discharges the four structural H2 reduction steps; does not close the parent open AME existence conjectures)*.
   - Direct non-degenerate Mathlib repairs for all 5 audited LTS `"confirmed"` problems.
4. **Eleven-Engine Classical Polyglot & Quantum Differential Stack (Strictly Outside Lean Trust Base, 11/11 PASS):**
   - Safe Rust (`#![forbid(unsafe_code)]`, `clippy -D warnings`), Zig 0.17 (`ReleaseFast`), ISO C11 (`-Werror -Wconversion -Wshadow`), C11 100,000-case Lexer Fuzzer (`43,708` naive desyncs vs `0` char-aware failures), C11 Mutation Suite (`6/6 = 100%` kill rate), ISO C++20 (`constexpr static_assert`), Hand-written x86-64 Win64 ABI Assembly (`ame_w5_kernel.S`), Moonlab v1.2.1 6-qubit WASM classical simulator (exact tampered control purity `71/512`), unmodified QGTL C11 differential geometry (`171/171` orthogonal Knill–Laflamme rays, `g_{tt} = 1/4`), QRNG C11 deterministic classical mixer twin (bit-exact `first5` match with Moonlab), and Eshkol v1.3.6 live LLVM-JIT (`eshkol-run -r`).

---

## Quickstart

Clone the repository and verify the zero-Mathlib Lean 4.35.0 proofs, 11-engine classical stack, pytest/Hypothesis property tests, and 3 × 1,000 indexed hardening suite from a clean checkout:

```powershell
# 1. Six-kernel Lean 4.35.0 sovereign core + Palomar + live negative tamper gate
python3.13 scripts/verify_six_kernels.py

# 2. Lean 4.33.1 Mathlib + FormalConjectures bridge (all 8 files)
python3.13 scripts/verify_mathlib_bridge.py

# 3. Eleven-engine classical polyglot & quantum differential stack (+ UBSan)
python3.13 scripts/run_polyglot_stack.py

# 4. Pytest falsifiable, Hypothesis property-based & privacy-leak suite
pytest -v tests/test_all.py

# 5. Full 3 x 1,000 indexed hardening suite + master end-to-end verification
python3.13 scripts/verify_all.py
```

## Usage Examples

- **Inspect the pure Python exact oracle:** `python reference/oracle.py` (prints JSON verification of $C_4$, `MO-298064`, `OEIS A357127` `(35, 61)`, `MO-217457` period-3 determinants, and all 20 balanced cuts + 693 low-weight Paulis of $|W_5\rangle$).
- **Run Safe Rust (`#![forbid(unsafe_code)]`):** `cd rust && cargo test --release && cargo run --release`.
- **Re-compile the 11-page AMS-LaTeX preprint:** `cd paper && tectonic -X compile main.tex --outdir build`.
- **Verify zero `#print axioms` drift against live Lean 4.35.0:** `python3.13 scripts/check_readme_axioms.py`.

---

## Verbatim `#print axioms` Audit (`lean/VerifyAxioms.lean`)

Verified drift-free by `scripts/check_readme_axioms.py`. Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms (26 of 36 audited theorems use zero `Classical.choice`):

<!-- AXIOMS_START -->
```text
'Palomar.erratum1_mo107437_c4_and_phase_transition' depends on axioms: [propext, Quot.sound]
'Palomar.erratum2_mo298064_infinite_family_and_finite_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.erratum3_a357127_complete_resolution' depends on axioms: [propext, Quot.sound]
'Palomar.erratum4_mo331165_nondegenerate_solenoidal' depends on axioms: [propext, Quot.sound]
'Palomar.erratum5_mo217457_nondegenerate_insurance_det' depends on axioms: [propext, Quot.sound]
'Palomar.chainB_scott_purity_and_ame6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.chainB_lean_lexer_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSAudit.CycleBlockSpectrum.c4_exact_imag_eigenvector' depends on axioms: [propext, Quot.sound]
'LTSAudit.CycleBlockSpectrum.cycle_spectral_phase_transition' depends on axioms: [propext, Quot.sound]
'LTSAudit.SymMatrixTraceRank.not_sq_neg_one_mod_prime_3mod4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSAudit.SymMatrixTraceRank.mo298064_infinite_family_p_mod4_eq3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSAudit.SymMatrixTraceRank.finite_nondegenerate_counterexamples' does not depend on any axioms
'LTSAudit.A357127Complete.bouras_conjecture1_universal' depends on axioms: [propext, Quot.sound]
'LTSAudit.A357127Complete.a357127_sum_identity' depends on axioms: [propext, Quot.sound]
'LTSAudit.A357127Complete.a357127_exact_gcd_obstruction' depends on axioms: [propext, Quot.sound]
'LTSAudit.A357127Complete.a357127_nondegenerate_refutation_35_61' depends on axioms: [propext, Quot.sound]
'LTSAudit.SolenoidalCurrentPDE.div_cross_const_eq_neg_dot_curl' depends on axioms: [propext, Quot.sound]
'LTSAudit.SolenoidalCurrentPDE.witness_rho_and_grad_strictly_pos' depends on axioms: [propext]
'LTSAudit.SolenoidalCurrentPDE.witness_not_parallel_anywhere' depends on axioms: [propext, Quot.sound]
'LTSAudit.InsuranceRecurrenceDet.witness_pmf_nondegenerate' depends on axioms: [propext, Quot.sound]
'LTSAudit.InsuranceRecurrenceDet.mo217457_nondegenerate_refutation' depends on axioms: [propext, Quot.sound]
'LTSAudit.ScottPurityAndAME6.scott_purity_bound_and_equality' depends on axioms: [propext, Quot.sound]
'LTSAudit.ScottPurityAndAME6.w5_all_20_balanced_cuts_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'LTSAudit.ScottPurityAndAME6.w5_scott_purity_exact_all_20_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSAudit.ScottPurityAndAME6.w5_all_693_low_weight_paulis_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSAudit.LeanLexerSoundness.naive_lexer_desync_witness' depends on axioms: [propext]
'LTSAudit.LeanLexerSoundness.charAware_immune_to_char_comment_desync' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSAudit.NonVacuity.nonvacuity_cycle_phase_c4' does not depend on any axioms
'LTSAudit.NonVacuity.nonvacuity_primes_3mod4' depends on axioms: [propext, Quot.sound]
'LTSAudit.NonVacuity.nonvacuity_a357127_n2' depends on axioms: [propext, Quot.sound]
'LTSAudit.NonVacuity.nonvacuity_scott_purity_2x2' depends on axioms: [propext]
'LTSAudit.AdversarialTests.adversarial_tampered_w5_fails_ame6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LTSAudit.AdversarialTests.adversarial_const_density_vanishing_grad' does not depend on any axioms
'LTSAudit.AdversarialTests.adversarial_a357127_n16_degenerate' depends on axioms: [propext, Quot.sound]
'LTSAudit.AdversarialTests.adversarial_routh_sign_separation' does not depend on any axioms
'LTSAudit.AdversarialTests.adversarial_non_maximally_mixed_strict_purity' depends on axioms: [propext]
```
<!-- AXIOMS_END -->

---

## Documentation & Governance Map

- **Epistemic Integrity:** [`CLAIMS.md`](CLAIMS.md) · [`FALSIFIABILITY.md`](FALSIFIABILITY.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`REPLICATION.md`](REPLICATION.md) · [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md)
- **Audit & Hardening:** [`HARDENING_INDEX.md`](HARDENING_INDEX.md) · [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`DEVIATIONS.md`](DEVIATIONS.md) · [`ERRATA.md`](ERRATA.md)
- **Outreach Drafts (Human Review Only):** [`outreach/github_issues/`](outreach/github_issues/) (10 drafts) · [`outreach/EMAIL_DRAFTS.md`](outreach/EMAIL_DRAFTS.md)
- **Licensing & Metadata:** [`LICENSE`](LICENSE) (Apache-2.0) · [`LICENSE-DOCS`](LICENSE-DOCS) (CC-BY-4.0) · [`REUSE.toml`](REUSE.toml) · [`CITATION.cff`](CITATION.cff) · [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) · [`repo.yaml`](repo.yaml)
