# lts-causality-errata-frontier

Zero-Mathlib, zero-`Classical.choice` six-kernel Lean 4.35.0 formalization of the Universal Central-by-Metabelian Spacetime-Causality No-Go Theorem (`[G'', G] = 1`), the unique minimal separating group `S_4` (`744 + 288 * 16^m` exact tower), and a commit-pinned December 7, 2026 three-site forensic errata audit of LeftToSolve.

![lts-causality-errata-frontier social preview](docs/media/social-preview.png)

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero--Mathlib)-blue.svg)](lean/lean-toolchain)
[![Six Kernels](https://img.shields.io/badge/Kernels-6%2F6%20PASS-brightgreen.svg)](results/six_kernels_report.json)
[![Axioms](https://img.shields.io/badge/Classical.choice-0%20(propext%2C%20Quot.sound)-brightgreen.svg)](results/lean_axioms.txt)
[![Oracles](https://img.shields.io/badge/Polyglot%20Engines-9%2F9%20PASS-brightgreen.svg)](results/all_oracles_summary.json)
[![Code License](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License](https://img.shields.io/badge/Docs%20%26%20Paper-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![Project Status: Active](https://img.shields.io/badge/status-active-brightgreen.svg)](ROADMAP.md)

> **Publication Status:** Independent research preprint (**not peer reviewed**). Author: **Alexander Stephen Donahue** (Independent Researcher, Spokane, WA, USA; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648); `0_0@0thernes.art`). `status: active` (v1.0.0).

---

## Core Results

1. **Exact Dihedral Counting Formula & Errata (`LtsCausality.GroupCore`):** For all $n \ge 1$,
   $|\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(D_n))| = n^3 + 3n^2 + 4n$ ($n$ odd) and $n^3 + 6n^2 + 16n$ ($n$ even), giving `66, 224, 220, 528, 518` for $D_3 \dots D_7$ and correcting all five counts (`48, 176, 160, 384, 392`) reported in Fan ([arXiv:2509.03544v1](https://arxiv.org/abs/2509.03544)).
2. **Universal Central-by-Metabelian Spacetime-Causality No-Go (`LtsCausality.AllenSwenbergClasp`):** Factoring the 8-crossing Allen–Swenberg clasp through the clasp commutator variety $\mathcal{C}(G, t) = \{\alpha \in G : \alpha = t^{-1}\alpha^{-1} t \alpha t\}$ proves that **every** group with $[G'', G] = 1$ (equivalently $\mathrm{Inn}(G) = G/Z(G)$ metabelian) gives a constructive image-subquandle-preserving bijection $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$ for all $m \ge 0$. This refutes Fan (Theorems 5.1 & 6.1, Conjecture 6.1) for all $D_n$ and rules out even the non-metabelian order-24 group $\mathrm{SL}(2,\mathbb{F}_3)$ (`1,824 = 1,824`).
3. **Unique Minimal Separating Group $S_4$ & Exact $16^m$ Tower (`LtsCausality.S4CausalityTower`):** At order 24, $S_4 \cong V_4 \rtimes S_3$ ($[S_4'', S_4] = V_4 \neq 1$) exhibits Klein-$V_4$ 4-fold wing branching with exact output cancellation (`0/576` bad outputs), yielding a constructive global bijection and the exact exponential tower:
   $$|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m = 1032 + 288 \cdot (16^m - 1) \qquad (m \ge 0),$$
   giving `1,032; 5,352; 74,472; 1,180,392; 18,875,112` for $L_0 \dots L_4$.
4. **Live December 7, 2026 LeftToSolve Three-Site Forensic Audit (`data/lts_dec7_2026_snapshot.json`):** Zero-overlap formal refutations of `arxiv-2509.03544` (`60` pts), `wp-what-is-the-smallest-skewes-s-number` (PR #213545, `96` pts; offset $\mathrm{Li}(2)=0$ collapses Skewes's number to `2`, whereas 237 kernel-checked Taylor bounds prove $\pi(n) < \mathrm{li}(n)$ for all $2 \le n \le 200$), `mo-263955` (`62` pts; `T2Space` + `sierpinskiExponential` forces $X = \emptyset$), scoreboard incentive inversion (`93,865` retained `misstated` points; `10.42%` confirmed `open` points), and the live `tools/lint.py:600` `eval()` exponentiation DoS bug with a tested offline AST patch (`patches/lint_py_ast_and_placeholder_fix.diff`).

---

## Quickstart

All formal proofs, polyglot oracles, tests, and the AMS-LaTeX white paper reproduce from a clean clone using one-word `just` recipes (or direct Python commands):

```bash
# 1. Verify all 60 Lean 4.35.0 theorems across all 6 independent kernels + tamper gate
just lean        # or: python scripts/verify_six_kernels.py

# 2. Build & differentially cross-check all 9 polyglot and classical-companion engines
just oracles     # or: python scripts/run_all_oracles.py

# 3. Run falsifiable, negative, property, differential, and patch-security tests
just test        # or: pytest tests/test_all.py -v

# 4. Regenerate publication figures and compile the AMS-LaTeX white paper + arXiv tarball
just paper       # or: python scripts/generate_figures.py && python scripts/build_paper.py

# 5. Run full end-to-end verification, 3x1,000 hardening, and Build Standard v1.2.0 audit
just reproduce   # or: python scripts/verify_all.py
```

---

## Usage & Examples

Inspect the standalone quick verifier in [`examples/verify_quick.py`](examples/verify_quick.py):

```bash
python examples/verify_quick.py
```

Key repository artifacts:
- **White Paper (9 pp., `0.00 pt` overfull, `0` underfull):** [`dist/Donahue_2026_lts_causality_errata_frontier.pdf`](dist/Donahue_2026_lts_causality_errata_frontier.pdf) and clean-room [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Lean 4.35.0 Proof Suite:** [`lean/LtsCausality/`](lean/LtsCausality/), [`lean/Challenge.lean`](lean/Challenge.lean), [`lean/Solution.lean`](lean/Solution.lean), [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean), [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean), [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean)
- **Tested Upstream Patch & Staged Outreach:** [`patches/lint_py_ast_and_placeholder_fix.diff`](patches/lint_py_ast_and_placeholder_fix.diff), [`outreach/`](outreach/)
- **Strategic Guides & Master Prompt:** [`docs/LTS_SETUP_AND_SPOILER_GUIDE.md`](docs/LTS_SETUP_AND_SPOILER_GUIDE.md), [`docs/REFERENCE_DEDUP_AND_10REPO_UPGRADE.md`](docs/REFERENCE_DEDUP_AND_10REPO_UPGRADE.md), [`docs/MASTER_PROMPT_v3.md`](docs/MASTER_PROMPT_v3.md)

---

## Honest Verification Boundary

| Layer | Verifier / Engine | Trust Role | Measured Result |
|---|---|---|---|
| **Kernel 1** | `lean 4.35.0 --wfail` | Primary Lean C++ kernel (`module`, `autoImplicit=false`) | PASS (`1.79 s`, `12` files, `0` warnings) |
| **Axioms** | `lean/VerifyAxioms.lean` | `#print axioms` audit across all 60 headline theorems | PASS (`60` theorems, `0` `Classical.choice`, `9` zero-axiom) |
| **Kernel 2** | `leanchecker --fresh LtsCausality.All` | Independent fresh C++ kernel replay | PASS (`208.87 s`) |
| **Kernel 3** | `leanchecker-paranoid --fresh LtsCausality.All` | Paranoid C++ invariant kernel replay | PASS (`188.55 s`) |
| **Kernel 4** | `con-leche --verified` | Independent Rust kernel (`2,478` decls / `15.3 MB` NDJSON) | PASS (`4.19 s`) |
| **Kernel 5** | `con-ron --verified` | Independent arena Rust kernel (`2,478` decls) | PASS (`2.42 s`) |
| **Kernel 6** | `nanoda_bin` (`unpermitted_axiom_hard_error: true`) | Independent Rust kernel with hard axiom gate (`2,731` decls) | PASS (`8.48 s`) |
| **Locks & Tamper** | `Challenge`/`Palomar` locks + negative tamper check | Statement lock (`7/7`, `2/2`) + false `1032=160` rejection | PASS (`rc=1` rejected) |
| **Oracles 1–6** | Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM ASM (`6/6` mutants killed), C++20, Eshkol, Python | Independent executable cross-checks (outside Lean kernel) | PASS (`6/6` + `4/4` differential checks) |
| **Companions 7–9*** | Moonlab WASM 1.2.1, QGTL `differential_geometry.c`, QRNG seeded mixer | **Classical CPU diagnostics strictly outside trust base** (no quantum hardware or hardware entropy) | PASS (`3/3`) |

---

## Verbatim `#print axioms` Ledger (`results/lean_axioms.txt`)

Verified automatically against `results/lean_axioms.txt` by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py) (zero `Classical.choice`, zero `sorryAx`, zero custom axioms):

```text
'LtsCausality.GroupCore.dih_metabelian' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_central_by_metabelian' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_exact_formula' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d3' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d4' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d5' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d6' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d7' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d8' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.dih_hh_d9' depends on axioms: [propext, Quot.sound]
'LtsCausality.GroupCore.fan_d5_160_refuted' depends on axioms: [propext, Quot.sound]
'LtsCausality.AllenSwenbergClasp.claspCore_iff_variety' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.claspCanon_outputs_recover_wing' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.clasp_unique_of_central_by_metabelian' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.central_by_metabelian_left_inv' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.central_by_metabelian_right_inv' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.canonical_wing_in_subquandle' depends on axioms: [propext]
'LtsCausality.AllenSwenbergClasp.fan_arxiv_2509_03544_dihedral_nogo' depends on axioms: [propext, Quot.sound]
'LtsCausality.S4CausalityTower.SL23.sl23_central_by_metabelian' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.SL23.sl23_causality_nogo' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.SL23.sl23_hhCount_eq_1824' does not depend on any axioms
'LtsCausality.S4CausalityTower.S4.v4Embed_mul_mem_claspVariety' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.S4.s4Clasp_outputs_recover_wing' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.S4.s4Clasp_injective' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.S4.s4ASm_left_inv' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.S4.s4ASm_right_inv' depends on axioms: [propext]
'LtsCausality.S4CausalityTower.S4.s4_exponential_tower_exact' depends on axioms: [propext, Quot.sound]
'LtsCausality.S4CausalityTower.S4.s4_tower_values_0_to_4' depends on axioms: [propext, Quot.sound]
'LtsCausality.S4CausalityTower.S4.s4_strict_monotonicity' depends on axioms: [propext, Quot.sound]
'LtsCausality.S4CausalityTower.S4.s4_separates_all_Lm_from_HH' depends on axioms: [propext, Quot.sound]
'LtsCausality.SkewesCollapse.leastFrom_spec' depends on axioms: [Quot.sound]
'LtsCausality.SkewesCollapse.offset_Li_collapses_skewes_to_2' depends on axioms: [propext, Quot.sound]
'LtsCausality.SkewesCollapse.all_quarter_lnUpper_certified' does not depend on any axioms
'LtsCausality.SkewesCollapse.all_int_lnUpper_certified' does not depend on any axioms
'LtsCausality.SkewesCollapse.principal_li_exceeds_pi_all_2_to_200' depends on axioms: [propext]
'LtsCausality.SkewesCollapse.offset_Li_fails_at_2_and_3' depends on axioms: [propext, Quot.sound]
'LtsCausality.SierpinskiVacuity.sierpinski_exponential_t1_forces_empty' depends on axioms: [propext]
'LtsCausality.SierpinskiVacuity.mo_263955_vacuity_collapse' depends on axioms: [propext, Quot.sound]
'LtsCausality.SierpinskiVacuity.sierpinski_is_T0' does not depend on any axioms
'LtsCausality.SierpinskiVacuity.sierpinski_not_T1' does not depend on any axioms
'LtsCausality.SierpinskiVacuity.sierpinski_not_T2' does not depend on any axioms
'LtsCausality.SierpinskiVacuity.sierpinski_is_exponential_over_unit' depends on axioms: [propext, Quot.sound]
'LtsCausality.LtsSoundnessMetatheory.live_lts_incentive_inverted' depends on axioms: [propext]
'LtsCausality.LtsSoundnessMetatheory.repaired_lts_incentive_aligned' depends on axioms: [propext]
'LtsCausality.LtsSoundnessMetatheory.tower2_5_exceeds_10_pow_19659' depends on axioms: [propext, Quot.sound]
'LtsCausality.LtsSoundnessMetatheory.buggy_lint_accepts_dos_payload' does not depend on any axioms
'LtsCausality.LtsSoundnessMetatheory.safeEval_sound_and_bounded' depends on axioms: [propext]
'LtsCausality.LtsSoundnessMetatheory.safe_lint_rejects_dos_and_accepts_valid' depends on axioms: [propext]
'LtsCausality.NonVacuity.nonvac_dihedral_d5' depends on axioms: [propext, Quot.sound]
'LtsCausality.NonVacuity.nonvac_sl23_nogo' depends on axioms: [propext]
'LtsCausality.NonVacuity.nonvac_s4_fourfold_branching' depends on axioms: [propext]
'LtsCausality.NonVacuity.nonvac_skewes_offset_collapse' depends on axioms: [propext, Quot.sound]
'LtsCausality.NonVacuity.nonvac_sierpinski_repair' does not depend on any axioms
'LtsCausality.NonVacuity.nonvac_safe_eval' depends on axioms: [propext]
'LtsCausality.AdversarialTests.s4_not_central_by_metabelian' depends on axioms: [propext]
'LtsCausality.AdversarialTests.sl23_not_metabelian' depends on axioms: [propext]
'LtsCausality.AdversarialTests.fan_all_five_reported_counts_refuted' depends on axioms: [propext, Quot.sound]
'LtsCausality.AdversarialTests.s4_separates_L0_L1_L2' depends on axioms: [propext, Quot.sound]
'LtsCausality.AdversarialTests.safeEval_rejects_overflow' depends on axioms: [propext]
'LtsCausality.AdversarialTests.sierpinski_fails_T1_and_T2' does not depend on any axioms
```

---

## Limitations & Licensing

- See [`LIMITATIONS.md`](LIMITATIONS.md) for explicit proof scope, real-vs-metaphor separation for classical companions, and open problems ($A_5$ closed-form tower).
- Code, Lean proofs, oracles, patches, and scripts: **Apache-2.0** ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)).
- White paper, PDFs, figures, datasets, outreach, and docs: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
