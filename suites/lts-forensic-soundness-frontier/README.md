<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# LTS Forensic Soundness & Decimal Kaprekar Frontier

Commit-pinned three-site forensic errata audit of LeftToSolve, formal Lean 4.35.0 refutation of the `mo-474314` connectivity claim, and constructive zero-`Classical.choice` proofs for decimal Kaprekar periodic orbits (`OEIS A164735`, `OEIS A164736`, 7-cycles, and the 5D homogeneous unbounded-period dichotomy).

[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(6%20Kernels)-009E73.svg)](results/six_kernels_report.json)
[![Axioms: Zero Classical.choice](https://img.shields.io/badge/Axioms-Zero%20Classical.choice-0072B2.svg)](results/lean_axioms.txt)
[![Polyglot Oracles](https://img.shields.io/badge/Native%20Oracles-6%2F6%20PASS-009E73.svg)](results/polyglot_summary.json)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Manuscript%20%26%20Docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

> **Preprint & Epistemic Notice:** Independent technical research repository by **Alexander Stephen Donahue** (Independent Researcher, Spokane, WA, USA; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)). **Not peer reviewed.** AI coding assistance was used under human direction; every formal theorem is checked from scratch by six independent Lean 4.35.0 kernels with zero `Classical.choice`, and every numerical claim is cross-checked by six independent native engines outside the Lean trust base. See [`LIMITATIONS.md`](LIMITATIONS.md) and [`CLAIMS.md`](CLAIMS.md).

---

## Executive Highlights

1. **Three-Site Forensic Errata Audit (`data/forensic_audit/`, OMA commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`, 2026-12-06):**
   - Across all **1,036** reuse candidates from `wiki.lefttosolve.com/api/reuse?state=all` (`1,030` Lean files fetched): **353** prefix-truncation collisions (`344` past char 950; `350` marked `ok=true`) + **43** unqualified-identifier namespace captures = **396 / 1,036 (38.22%) proven false positives**.
   - Within the **22** headline `openNeeded = 0` ready-frontier claims: **18 / 22 (81.82%) false positives** (`11` truncation collisions including `ComplexityTheory.P_ne_NP`, `Erdos20`, `Sumner`, `Goldberg-Seymour`, and `oeis-a164735` diverging at char 1,086 + `6` namespace captures + `1` flagged `erdos-558`).
   - `open_review.json` (2026-11-28): **6,736 / 9,835 (68.49%)** non-confirmed (`4,569` known, `2,167` flagged, `3,099` confirmed open). Dead HTTP 404 link on `/papers` and `/papers/wanted`: `proofs/opg-alexas-conjecture-on-primality.lean`.
2. **Formal Refutation of Zenodo `10.5281/zenodo.24770135` (`mo-474314`):**
   - Verbatim `graphR` (24v, 84e) has exact $\kappa(R) = 7$ (constructive Menger 7-disjoint-path certificates across all 192 non-adjacent pairs), $\chi(R) = 4$, and Fiedler eigenvalue $\lambda_2(R) = 2.535898$.
   - Verbatim `graphG` (48v, 177e) has $\delta(G) = 7$ and an induced $K_6$ ($\chi(G) \ge 6$), but exact vertex connectivity **$\kappa(G) = 3$** via explicit separator `[Sum.inl 0, Sum.inl 1, Sum.inl 2]` and a **$7.824\times$ Fiedler spectral collapse** ($\lambda_2(G) = 0.324112$). Combined with Huang & Zhang ([arXiv:2605.06378](https://arxiv.org/abs/2605.06378)), **MathOverflow 474314 remains OPEN**.
3. **Homogeneous 5D Kaprekar Lyapunov & Complete Unbounded-Period Dichotomy Theorem (1/1 Original):**
   - Exact mass conservation $M' = M$, global Lyapunov $u' \le u$, second Lyapunov $\min(v_1, 2u)$ non-decreasing on $\{2u \le v_4\}$, regular-cone order-3 isometry, 2-parameter singular period-2 family, and the **Complete Unbounded-Period Dichotomy Theorem**: every periodic orbit remaining in $\{2u \le v_4\}$ satisfies $\Phi^2(x) = x$ or $\Phi^3(x) = x$ (zero periods $\ge 4$ for arbitrary mass).
4. **Connected Periodic Orbit Families Rescuing `OEIS A164735` & `OEIS A164736`:**
   - **OEIS A164736 (5-cycles):** All 6 disjoint 2-parameter families + 30-state fingerprint disjointness + exact reduced degree-9 generating function & Chai Wah Wu order-9 recurrence ($n \ge 16$).
   - **OEIS A164735 (3-cycles):** Unbalanced $8+2(a+b+c)$ and canonical balanced `bal3Canon` families + Kauers–Koutschan degree-23 generating function & order-23 recurrence ($n \ge 26$).
   - **7-Cycles & 4-Cycles:** Infinite 7-cycle family ($6 + 2t$) and both 5-digit 4-cycles (`61974`, `62964`); zero 6-cycles through $n = 35$.

![Three-site forensic audit of LeftToSolve](docs/media/fig1_lts_forensic_audit.svg)

![Structural and spectral refutation of mo-474314](docs/media/fig2_mo474314_collapse.svg)

![Exact Kaprekar cycle census and homogeneous Lyapunov dichotomy](docs/media/fig3_kaprekar_cycles_and_lyapunov.svg)

---

## Quickstart

Clone the repository and run the full end-to-end verification pipeline (`just reproduce` or individual targets):

```bash
git clone https://github.com/0thernes/lts-forensic-soundness-frontier.git
cd lts-forensic-soundness-frontier

# 1. Verify all 203 Lean 4.35.0 theorems across all 6 independent kernels + live negative tamper gate
python scripts/verify_six_kernels.py

# 2. Build and run all 6 independent polyglot native verification engines
python scripts/run_all_oracles.py

# 3. Run Python differential, property, forensic SHA-256, and negative tests
pytest -v tests/

# 4. Verify README verbatim axiom audit block against live Lean output
python scripts/check_readme_axioms.py

# 5. Reproduce everything from scratch (Lean + 6 oracles + pytest + citations + figures + paper + audit)
just reproduce
```

---

## Usage Examples

- **Inspect the frozen manuscript PDF:** [`dist/Donahue_2026_lts_forensic_soundness_frontier.pdf`](dist/Donahue_2026_lts_forensic_soundness_frontier.pdf) (compiled from [`paper/main.tex`](paper/main.tex) with `0` overfull hboxes, `0` undefined refs, and clean-room verified [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)).
- **Explore the WCAG 2.2 AA interactive HTML blueprint:** open [`docs/site/index.html`](docs/site/index.html) locally in any browser (zero external CDN calls).
- **Run a quick standalone verification example:**
  ```bash
  python examples/verify_quick.py
  ```
- **Inspect ready-to-file upstream errata and patches:** see [`outreach/README.md`](outreach/README.md) and [`patches/`](patches/).
- **Verify cryptographic timestamps (RFC 3161 DigiCert + 3-calendar OpenTimestamps):**
  ```bash
  python scripts/stamp_timestamps.py --verify --negative-test
  ```

---

## Six Independent Lean 4.35.0 Kernels & Six Polyglot Native Engines

| Layer | Verifier / Engine | Verified Scope | Status |
| :--- | :--- | :--- | :--- |
| Lean Kernel 1 | `lean` (`lake build --wfail`) | 203 theorems across 10 files, 0 Mathlib, 0 warnings | **PASS** (`0.193s`) |
| Lean Kernel 2 | `leanchecker --fresh` | `PalomarSolution` + full `LtsFrontier` | **PASS** (`118.650s`) |
| Lean Kernel 3 | `leanchecker-paranoid --fresh` | Full paranoid independent re-check | **PASS** (`109.997s`) |
| Lean Kernel 4 | `con-leche --verified` | `59,596` exported declarations | **PASS** (`23.518s`) |
| Lean Kernel 5 | `con-ron --verified` | `59,596` exported declarations | **PASS** (`15.414s`) |
| Lean Kernel 6 | `nanoda_bin` | `61,050` exported declarations | **PASS** (`103.883s`) |
| Tamper Gate | Live negative tamper check | Mutated `VertexConnected adjG 7` rejected (`rc=1`) | **PASS** (`1.561s`) |
| Native Engine 1 | Safe Rust (`#![forbid(unsafe_code)]`, 0 deps) | `4,868,562` histograms ($n \le 35$) + 100k int + `mo-474314` | **PASS** (`7.008s`) |
| Native Engine 2 | Zig 0.17.0 | `1,421,511` histograms ($n \le 28$) + exact max-flow | **PASS** (`1.485s`) |
| Native Engine 3 | ISO C11 + x86-64 NASM ASM | 100k fuzz + 452 family checks + **6/6 mutants killed** | **PASS** (`84.446s`) |
| Native Engine 4 | C++20 (`-O3 -Wall -Wextra -Werror`) | `458,752` $\Phi$ states + Fiedler $\lambda_2$ ($7.824\times$ drop) | **PASS** (`0.130s`) |
| Native Engine 5 | Native Eshkol (`eshkol-run.exe -r`) | 54 5-cycles, 27 unbal. 3-cycles, 6 7-cycles, 4-cycles | **PASS** (`0.300s`) |
| Native Engine 6 | Classical RNG Companion (MIT) | `50,000` seeded samples (`0x57cc82bb4da04591`), 0 diff | **PASS** (`0.598s`) |
| Classical Companion 7 | QGTL Differential Geometry (MIT C) | 5D metric trace `5.0`, equilateral order-3 orbit `2.828427` | **PASS** (`results/qgtl_companion.json`) |
| Classical Companion 8 | Moonlab WASM State-Vector (MIT Node) | 3-qubit cut-3 uniform (`5.55e-17` err) & GHZ (`0.5`/`0.5`) | **PASS** (`results/moonlab_companion.json`) |

---

## Verbatim Lean 4.35.0 Axiom Audit (`results/lean_axioms.txt`)

All **68** audited headline declarations across all five modules, `Solution.lean`, and `PalomarSolution.lean` use **ZERO `Classical.choice`**, **ZERO `sorryAx`**, **ZERO `Lean.ofReduceBool`**, and depend strictly on a subset of `[propext, Quot.sound]`. Checked automatically against live `VerifyAxioms.lean` output by `scripts/check_readme_axioms.py`.

<!-- AXIOMS_START -->
```text
'LtsFrontier.SoundnessMetatheory.prefix_truncation_equates_contradictions' depends on axioms: [propext]
'LtsFrontier.SoundnessMetatheory.prefix_truncation_collapses_dag' depends on axioms: [propext]
'LtsFrontier.SoundnessMetatheory.unqualified_name_capture_unsound' does not depend on any axioms
'LtsFrontier.SoundnessMetatheory.oeis_a217494_ne_a217500' does not depend on any axioms
'LtsFrontier.SoundnessMetatheory.qualified_name_matching_sound' depends on axioms: [propext]
'LtsFrontier.SoundnessMetatheory.disjunctive_disproof_from_right_branch' does not depend on any axioms
'LtsFrontier.SoundnessMetatheory.disjunctive_disproof_leaves_headline_true' does not depend on any axioms
'LtsFrontier.SoundnessMetatheory.autoImplicit_flips_truth_value' does not depend on any axioms
'LtsFrontier.SoundnessMetatheory.four_soundness_obstructions_unified' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphR_regular_7' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphR_edge_count' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphR_four_colorable' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphR_not_three_colorable' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphR_seven_connected' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphR_not_eight_connected' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphG_min_degree_ge_7' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphG_edge_count' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphG_has_K6' depends on axioms: [propext]
'LtsFrontier.Mo474314Refutation.graphG_not_five_colorable' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphG_cut3_separates_inl6_inr6' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphG_not_four_connected' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphG_not_seven_connected' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.graphG_three_connected' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Mo474314Refutation.mo474314_complete_connectivity_refutation' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCore.adjRS_global_laws' does not depend on any axioms
'LtsFrontier.KaprekarCore.isBalancedRS_iff' does not depend on any axioms
'LtsFrontier.KaprekarCore.kapStep_balancedHist' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_495' does not depend on any axioms
'LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_6174' does not depend on any axioms
'LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_5digit_4cycles' does not depend on any axioms
'LtsFrontier.KaprekarCore.kapStep_matches_kaprekarInt_8digit_3cycle' does not depend on any axioms
'LtsFrontier.KaprekarHomogeneous.homogStep_mass_conserved' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_u_monotone' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_regular_cone' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_regular_cone_order3' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_second_lyapunov' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_period2_family' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarHomogeneous.homogStep_periodic_on_u_le_v4_period_2_or_3' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.kapStep_shift_eNZ_e36' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.kapStep_shift_e36' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.fiveFam_exact_period5' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.fiveFam_complete_orbit_disjointness' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F5_gf_identity' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F5_reduced_gf_identity' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F5_chai_wah_wu_order9_recurrence' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F5_initial_values_match_A164736' does not depend on any axioms
'LtsFrontier.KaprekarCycles.unbal3_exact_period3' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.unbal3_orbit_disjoint' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.bal3Canon_exact_period3' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.bal3_exists_unique_canon' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.bal3Canon_orbit_disjoint' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F3_kauers_koutschan_gf_identity' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F3_chai_wah_wu_order23_recurrence' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.F3_initial_values_match_A164735' does not depend on any axioms
'LtsFrontier.KaprekarCycles.sevenFam_exact_period7' depends on axioms: [propext, Quot.sound]
'LtsFrontier.KaprekarCycles.fiveDigit_fourCycles_exact' depends on axioms: [propext]
'LtsFrontier.Solution.challenge_soundness_obstructions' depends on axioms: [propext]
'LtsFrontier.Solution.challenge_mo474314_refutation' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Solution.challenge_homogeneous_period_dichotomy' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Solution.challenge_oeis_a164736_five_cycles' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Solution.challenge_oeis_a164735_three_cycles' depends on axioms: [propext, Quot.sound]
'LtsFrontier.Solution.challenge_seven_and_four_cycles' depends on axioms: [propext, Quot.sound]
'Palomar.palomar_1_four_soundness_obstructions' depends on axioms: [propext]
'Palomar.palomar_2_mo474314_exact_connectivity_collapse' depends on axioms: [propext, Quot.sound]
'Palomar.palomar_3_homogeneous_kaprekar_unbounded_period_dichotomy' depends on axioms: [propext, Quot.sound]
'Palomar.palomar_4_oeis_a164736_six_families_and_order9_recurrence' depends on axioms: [propext, Quot.sound]
'Palomar.palomar_5_oeis_a164735_three_cycles_and_degree23_gf' depends on axioms: [propext, Quot.sound]
'Palomar.palomar_6_infinite_seven_cycle_family' depends on axioms: [propext, Quot.sound]
```
<!-- AXIOMS_END -->

---

## Licensing & Attribution

- **Source code** (`lean/`, `oracles/`, `scripts/`, `tests/`, `examples/`, `patches/`): [Apache-2.0](LICENSE)
- **Manuscript, figures, outreach dossiers, datasets, and documentation** (`paper/`, `dist/`, `docs/`, `outreach/`, `*.md`): [CC-BY-4.0](LICENSE-DOCS)
- **Third-party vendored components** (`third_party/`): see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) and [`REUSE.toml`](REUSE.toml).

Copyright (c) 2026 Alexander Stephen Donahue (`0_0@0thernes.art`).
