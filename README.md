# Right2Solve

<!-- HEADLINE_NUMBERS_START -->
[![Version](https://img.shields.io/badge/version-1.3.0-informational.svg)](VERSION)
[![License: Apache-2.0](https://img.shields.io/badge/code-Apache--2.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/papers%20%26%20docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

**Maintenance status:** `active-development`.

- Version: `1.3.0` (`VERSION`).
- Lean toolchain for the scoring package: `leanprover/lean4:v4.35.0`.
- Lean files: 415.
- Lake packages: 14.
- Theorem declarations outside challenge stubs and upstream snapshots: 1897.
- Mathematical findings in `findings.json`: 16.
- By kind: disproof by counterexample 1, vacuous hypothesis 4, degenerate witness 8, statement drift 2, erratum or typo 1.
- By status: fixed_upstream 0, no_longer_applies 2, open 14.
- LTS-ready (`tools/check.sh` executed here): 0.
- Drop-ins prepared and not executed: 2.
- LeftToSolve commit recorded in the registry: `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`.
- Epistemic notice, copied from `LIMITATIONS.md`: Independent scientific & forensic audit — not peer reviewed. Mega-Atlas grand problems retired there: 0 / 2,000.
- Axiom lines in `lean/AXIOMS_VERBATIM.txt`: 48.
<!-- HEADLINE_NUMBERS_END -->

Zero-Mathlib Lean scoring verification and a mathematical audit of public
LeftToSolve statements and proofs (`lefttosolve2/open-math-agents`). Author:
Alexander Stephen Donahue, GitHub `0thernes`. The code license is
[LICENSE](LICENSE). Manuscripts and docs use [LICENSE-DOCS](LICENSE-DOCS).

Where `lefttosolve.com` leads on throughput, crowd scale, and confirmed
problem families is stated in [LIMITATIONS.md](LIMITATIONS.md), in both the
arena and referee readings. The longer pillar writeup is archived at
[docs/readme-v1.3.0.md](docs/readme-v1.3.0.md).

![0thernes vs the live LTS top 10 and all of LTS, Dec 9 2026](paper/figures/fig1_ormec_composite.png)

## Quickstart

```bash
git clone https://github.com/0thernes/right2solve.git
cd right2solve
python3 scripts/build_datasets.py --verify-only
python3 scripts/verify_scoring_oracle.py
python3 scripts/build_findings.py
python3 scripts/lean_hygiene.py
(cd lean && lake build --wfail && lake env lean VerifyAxioms.lean)
bash scripts/build_all_lean.sh
```

`lake build` uses each package's default targets. Challenge files that contain
intentional `sorry` stubs are not default targets. `scripts/lean_hygiene.py`
rejects `sorry`, `admit`, `native_decide`, and custom `axiom` declarations in
proof modules.

## Verify

- Scoring axioms: `python3 scripts/check_readme_axioms.py` compares the block
  below with `lean/AXIOMS_VERBATIM.txt`.
- Every headline package that ships `VerifyAxioms.lean`:
  `bash scripts/axiom_report.sh`.
- Findings: `python3 scripts/build_findings.py` refreshes
  [FINDINGS.md](FINDINGS.md), [findings.json](findings.json), and
  [findings.csv](findings.csv).
- This README: `python3 scripts/render_readme.py --check`.
- LeftToSolve drop-ins that are actually prepared live in
  [lts-compat/](lts-compat/README.md). None are marked ready until
  `tools/check.sh` has been run.

## Usage

```bash
cd web && npm run dev
just data
just lean
just findings
just hygiene
bash scripts/verify_lean_six_kernels.sh
mkdir -p paper/build && tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs
```

Out-of-range query parameters on the read-only JSON routes are rejected.
`/api/live-delta` falls back to the pinned baseline when the upstream does
not answer. See [REPLICATION.md](REPLICATION.md) and [justfile](justfile).

## Links

- [FINDINGS.md](FINDINGS.md) — mathematical findings, kinds, and LTS-ready marks
- [lts-compat/README.md](lts-compat/README.md) — LeftToSolve drop-in lane
- [CLAIMS.md](CLAIMS.md) — local claim ledger
- [LIMITATIONS.md](LIMITATIONS.md) — epistemic boundaries
- [REPLICATION.md](REPLICATION.md) — replay steps
- [NOTICE](NOTICE) — Apache notice
- [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json)

## Scoring axiom receipt

<!-- LEAN_AXIOMS_START -->
```text
'Right2SolveScoring.fidelityPts_le_200' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.ormec1000_le_100000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.nat_log2_mono' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_mono_pdfs' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_kernels' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_theorems' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_mono_oracles' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_mono_raw' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_scores_exact' does not depend on any axioms
'Right2SolveScoring.lts_benchmarks_scores_exact' does not depend on any axioms
'Right2SolveScoring.othernes_beats_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_gt_3x_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.simplex_dominance_sufficient' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.componentwise_strict_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.lts_total_proofs_eq' does not depend on any axioms
'Right2SolveScoring.lts_total_points_eq' does not depend on any axioms
'Right2SolveScoring.lts_non_confirmed_points_gt_871_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_open_review_total_eq' does not depend on any axioms
'Right2SolveScoring.lts_flagged_gt_230_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_arxiv_non_novel_gt_944_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_wikipedia_zero_confirmed' does not depend on any axioms
'Right2SolveScoring.lts_daily_velocity_conservation' does not depend on any axioms
'Right2SolveScoring.lts_polarity_and_community_conservation' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_standard_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_simplex_corner_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_othernes_valid_and_saturates_asoi' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_all_entities_valid' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.NonVacuity.nonvac_lts_benchmarks_nonempty' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_fidelity_edge_branches' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_dominance_witness' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.jleguina_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.marcusbuffett_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_100' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_51' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_asoi_tighter_cap_999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_ormec_tighter_cap_99999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_lts_all_positive_fidelity' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p01_subindex_and_ormec_bounds' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p02_monotonicity_laws' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p03_othernes_exact_and_3x_standard_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p04_othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p05_lts_ledger_conservation_and_noise_bounds' does not depend on any axioms
'Right2SolveScoring.Palomar.p06_nonvacuity_and_honest_crossover_boundaries' depends on axioms: [propext, Quot.sound]
```
<!-- LEAN_AXIOMS_END -->
