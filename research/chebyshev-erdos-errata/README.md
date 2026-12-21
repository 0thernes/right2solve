# lts-chebyshev-erdos-errata

Six-kernel zero-`Classical.choice` Lean 4.35.0 formal refutations, number-theoretic obstructions (Mod-3 Sign-Locking for `mse-2615963` and Agoh–Giuga $3 \mid n$ parity jumps), eight-stack polyglot verification oracles, and a commit-pinned three-site forensic errata audit of Left to Solve (`lefttosolve.com`, `wiki.lefttosolve.com`, `open-math-agents`) and `Eval-stack/edens-conjecture`.

[![Status: Active](https://img.shields.io/badge/status-active-brightgreen.svg)](CLAIMS.md)
[![Lean 4.35.0: 6/6 Kernels](https://img.shields.io/badge/Lean%204.35.0-6%2F6%20kernels%20%7C%200%20Classical.choice-1b4965.svg)](data/verification/six_kernel_report.json)
[![Oracles: 8/8 Exact](https://img.shields.io/badge/Polyglot%20Oracles-8%2F8%20EXACT-2a9d8f.svg)](data/verification/polyglot_oracle_report.json)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](../../LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Docs%20%26%20Paper-CC--BY--4.0-lightgrey.svg)](../../LICENSE-DOCS)

> **Epistemic & Review Notice:** All 45 headline Lean 4.35.0 theorems are machine-checked across six independent kernels with zero `Classical.choice` and zero `sorry`; computational certificates are differentially cross-checked across eight independent language stacks; forensic audit metrics are pinned to `lefttosolve2/open-math-agents` commits `bbb6516520f25cab040f7d79443838f3ec29202c` & `c9fb3b6d83a450096f4325113516a49ad83bf59a` (2026-12-06). Erdős #142 remains open; the suite refutes false LeftToSolve reduction hypotheses and does not claim an asymptotic formula for $r_k(N)$. The accompanying manuscript has **not** undergone formal journal peer review. See [CLAIMS.md](CLAIMS.md) and [LIMITATIONS.md](LIMITATIONS.md).

## Headline Results

| Domain | Upstream Target | Verified Result | Epistemic Tier |
|---|---|---|---|
| **Erdős #142** (problem remains open) | `Erdos142.R8.H2`, `R20.H2`, `R21.H2` | Formal refutation of false LTS reduction hypotheses `R8.H2` & `R20.H2` at minimal witness $(k, N) = (4, 3)$ ($r_4(3) = 3 > 2 = r_3(3)$); correct monotonicity $r_{k_1}(N) \le r_{k_2}(N)$; exact tables $r_3, r_4$; asymptotic refutation of `R21.H2`. Does **not** prove an asymptotic formula for $r_k(N)$. | `kernel-checked` (6 kernels) |
| **Signed-Giuga / `mse-2615963`** | `mse-2615963` (LTS $r \le 4$) | Exact Chebyshev–Lucas unit & Pell norm-1 trace laws; Signed-Giuga Parity Law ($M \equiv r - 1 \pmod 2$); **Mod-3 Sign-Locking Theorem**; unconditional impossibility for ALL even $r \le 26$ ($r \le 35$ if $3 \mid n$, $6.5\times$ beyond LTS); explicit bare $M=0$ witnesses `105` & `58,476,705` killed by Mod-3 Sign-Locking. | `kernel-checked` (6 kernels) + 8-stack oracle |
| **Agoh–Giuga ($3 \mid n$)** | `AgohGiuga.R2.H1` (LTS `37 ≤ ω(n)`, `1 ≤ k`) | Proves $2 \mid k$ and $k \ge 2$ (eliminating $k = 1$) and unconditionally proves $\omega(n) \ge 4{,}097$ via rational quarter-dyadic telescoping (>110× stronger than LTS), plus certified $\omega(n) \ge 332{,}385$ via Safe Rust & C++20 prime sieve ($p \le 10^7$). | `kernel-checked` ($4{,}097$) + `certificate-checked` ($332{,}385$) |
| **Eden Conjecture Variant 3** | `Eval-stack/edens-conjecture` (`EmbeddedStrange`) | Affirms `MainProof` for Variants 1, 2, 4; formally separates Variant 3 via non-chaotic isometric Cantor comb of irrational-rotation 2-tori + non-vacuity witness `doubling_is_sensitive`. | `kernel-checked` (6 kernels) |
| **LTS Verifier & Three-Site Audit** | `open-math-agents`, `lefttosolve.com`, `wiki.lefttosolve.com` | Formal soundness theorems + tested unified-diff patches (`tools_lint_py.patch`, `tools_check_sh.patch`); 1,320 `private`/`protected` bypasses, 758 trivial MP splits, 22 live `openNeeded = 0` frontier bugs (incl. `P != NP`), 88.10% non-OEIS flagged/known rate, 129 local path leaks, `mo-172723` cross-ledger contradiction, 0 executable `native_decide` control. | `kernel-checked` + `empirical_audit` |
| **Confirmed MO Loophole Audit** | `mo-107437`, `mo-237999`, `mo-298064`, `mo-331165`, `mo-217457` | Eight zero-`Classical.choice` theorems formally exposing degenerate loopholes in five `confirmed` LTS MathOverflow disproofs (1-vertex `A=0` + `Multiset.erase 0`; `2×2` congruence symmetry making non-symmetric `[[1,-1],[0,0]]` vacuously irreducible; `1×1` matrix `m=1, t=1`; constant `ρ≡1`; zero-marginal 2-point PMF). | `kernel-checked` (6 kernels) |

## Publication Figures

![Erdos 142 exact monotonicity and Gibbs manifold](paper/figures/fig1_erdos142_monotonicity_and_gibbs.png)
![Signed-Giuga and Agoh-Giuga bounds and Chebyshev trace law](paper/figures/fig2_signed_giuga_agoh_bounds.png)
![Three-site Left to Solve forensic audit breakdown](paper/figures/fig3_lts_three_site_forensic_audit.png)

## Quickstart

Clone and verify the entire formal, polyglot, test, and audit stack from a clean checkout:

```bash
# 1. Verify all 6 independent Lean 4.35.0 kernels + 45 zero-Classical.choice axioms + live tamper test
python scripts/verify_lean_six_kernels.py

# 2. Build and differentially cross-check all 8 polyglot oracle stacks
python scripts/run_all_oracles.py

# 3. Run falsifiable, negative, property, differential, mutation, and hygiene pytest suites
pytest

# 4. Run Build Standard v1.2.0 audit, schema validation, and README axiom sync
pwsh -NoProfile -File scripts/Audit-Repo.ps1
python scripts/validate_repo_yaml.py
python scripts/check_readme_axioms.py

# Or run the single end-to-end verification pipeline:
just reproduce
```

## Usage & Zero-PR Outreach

- **11-Page Frozen Errata Monograph:** [`dist/Donahue_2026_lts_chebyshev_erdos_errata.pdf`](dist/Donahue_2026_lts_chebyshev_erdos_errata.pdf) & [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz) ([`dist/CHECKSUMS.sha256`](dist/CHECKSUMS.sha256)).
- **12 Zero-PR Review Reports & Direct Website Submitter:** [`outreach/README.md`](outreach/README.md), [`outreach/ONE_CLICK_ISSUES.md`](outreach/ONE_CLICK_ISSUES.md), and [`outreach/lts_direct_submit.py`](outreach/lts_direct_submit.py).

## Verbatim Lean 4.35.0 `#print axioms` Output (45/45 Zero `Classical.choice`)

Verified identically against [data/verification/verify_axioms.txt](data/verification/verify_axioms.txt) by `scripts/check_readme_axioms.py` and replayed across `lake build`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`:

<!-- AXIOMS_BEGIN -->
```text
'LtsChebyshevErdos.Erdos142.erdos142_R8_H2_false' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Erdos142.erdos142_R20_H2_false' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Erdos142.erdos142_correct_monotonicity' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Erdos142.erdos142_exact_table_r3' depends on axioms: [propext]
'LtsChebyshevErdos.Erdos142.erdos142_exact_table_r4' depends on axioms: [propext]
'LtsChebyshevErdos.Erdos142.erdos142_R21_H2_refutation_from_ratio_growth' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.EdenSeparation.eden_variant3_strict_separation' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.EdenSeparation.cantorComb_not_topologically_transitive' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.EdenSeparation.cantorComb_not_sensitive' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.EdenSeparation.doubling_is_sensitive' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.VerifierSoundness.dummy_reduction_discharges_H1_without_progress' does not depend on any axioms
'LtsChebyshevErdos.VerifierSoundness.unpatched_lint_bypassed_by_private_def' depends on axioms: [propext]
'LtsChebyshevErdos.VerifierSoundness.patched_lint_sound_and_complete' does not depend on any axioms
'LtsChebyshevErdos.VerifierSoundness.disproof_gating_keeps_false_branch_live' does not depend on any axioms
'LtsChebyshevErdos.VerifierSoundness.soundOpenNeeded_eq_zero_iff' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.chebC_unit_trace' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.chebC_quad_trace' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.chebSumMod_verified_small_primes' does not depend on any axioms
'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_crt' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_parity' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_odd_forces_M_zero' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_no_even_le_8' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_mod3_sign_lock' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_mod3_no_even_le_35' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_no_even_le_26' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.signed_giuga_105_bare_witness' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.strong_signed_giuga_105_refuted' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.five_prime_signed_primary_pseudoprime_witness' depends on axioms: [propext,
 Quot.sound]
'LtsChebyshevErdos.ChebyshevSignedGiuga.five_prime_witness_killed_by_mod3_lock' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_normal_set' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_odd_omega' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_kills_k_eq_1' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.AgohGiugaParity.agoh_giuga_mod3_omega_ge_4097' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Challenge.challenge_erdos142_R8_H2_false' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Challenge.challenge_strong_signed_giuga_no_even_le_26' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Challenge.challenge_agoh_giuga_mod3_kills_k_eq_1' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.Challenge.challenge_agoh_giuga_mod3_omega_ge_4097' depends on axioms: [propext, Quot.sound]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo107437_multiset_erase_leaves_zero_root' depends on axioms: [propext]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo107437_filter_nonzero_kills_loophole' depends on axioms: [propext]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo237999_congruence_preserves_symmetry' depends on axioms: [propext,
 Quot.sound]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo237999_nonsymmetric_vacuously_irreducible' depends on axioms: [propext,
 Quot.sound]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo237999_lts_witness_exploits_asymmetry' depends on axioms: [propext,
 Quot.sound]
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo298064_1x1_rank1_forces_nonzero_trace' does not depend on any axioms
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo331165_const_density_zero_grad_no_scalar' does not depend on any axioms
'LtsChebyshevErdos.ConfirmedLoopholeAudit.mo217457_degenerate_marginal_fails_strict_increase' depends on axioms: [propext]
```
<!-- AXIOMS_END -->

## Repository Map

- `lean/` — Zero-Mathlib Lean 4.35.0 formal proofs (`LtsChebyshevErdos/`), Palomar packaging (`Challenge.lean`, `Solution.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `AllTargets.lean`), and [lean/STATEMENT_FIDELITY.md](lean/STATEMENT_FIDELITY.md).
- `oracles/` — Eight-stack polyglot computational oracles (`rust/`, `zig/`, `c_asm/`, `cpp/`, `eshkol/`, `moonlab_qgtl_qrng/`).
- `paper/` & `dist/` — AMS-LaTeX monograph (`paper/main.tex`), vector figures, frozen PDF, arXiv tarball, and SHA-256 manifests.
- `outreach/` — Commit-pinned constructive errata reports and tested unified-diff patches (`outreach/patches/`).
- `data/` — Pinned forensic audit summary (`lts_forensic_audit_summary.json`), verification receipts (`data/verification/`), and `data/MANIFEST.sha256`.
- `tests/` — Falsifiable, negative, property-based, differential, mutation, patch regression, and repo hygiene test suites.
- `docs/` — Architecture, benchmarks, threat model, pre-registration, ADRs, ten-pass review, FAQ, and glossary.

## Author, Licensing & Status

- **Author & Copyright Holder:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`, `https://0thernes.art`)
- **Maintenance Status:** `status: active` (Build Standard v1.2.0)
- **Licenses:** Code under [Apache-2.0](../../LICENSE); manuscripts, PDFs, figures, outreach, datasets, and documentation under [CC-BY-4.0](../../LICENSE-DOCS).
