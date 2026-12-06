<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Statement Fidelity Audit (`lean/STATEMENT_FIDELITY.md`)

> **Independent scientific & forensic audit — not peer reviewed.** `0 / 2,000` Mega-Atlas grand problems retired.

This document establishes a **1-to-1 semantic correspondence** between every formal definition and theorem in the zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 suite (`lean/Right2SolveScoring/*.lean` and `lean/Solution.lean`), the exact integer / `fractions.Fraction` Python oracle (`scripts/verify_scoring_oracle.py`), the compiled dataset (`data/scorecard.json`), the strict TypeScript scoring engine (`web/src/lib/scoring.ts`), and the 23-page AMS-LaTeX white paper (`paper/main.tex`).

## 1. Definitional Fidelity (`Definitions.lean` ↔ Python Oracle ↔ TypeScript ↔ Paper)

| Lean 4.35.0 Symbol (`Right2SolveScoring`) | Python (`scripts/verify_scoring_oracle.py`) | TypeScript (`web/src/lib/scoring.ts`) | Mathematical / White Paper Specification |
|---|---|---|---|
| `EntityMetrics` (28 fields) | `data/scorecard.json["entities"][i]` + `_validate_entity_metrics` | `EntityMetrics` interface (Zod-validated) | 28 canonical raw metrics (identity + 7 ASOI + 8 FVTAI + 7 RSEI + 3 RCTI inputs) |
| `EntityMetrics.validBounds` | `_validate_entity_metrics` (`flagged ≤ reviewed`, `pct ≤ 100`, `fair4rs ≤ 16`) | `validateEntityMetrics` | Admissibility domain preventing division/cap smuggling |
| `fidelityPts` | `0 if reviewed_total == 0 else ((reviewed_total - flagged_bogus) * 200) // reviewed_total` | `fidelityPts` (`Math.trunc` / integer `BigInt`/safe int) | Exact floor signal-to-noise fidelity points in `[0..200]` |
| `asoi` | `compute_entity_scores(e)["asoi"]` | `computeEntityScores(e).asoi` | Academic Scholarly Output Index in tenths `[0..1000]` |
| `Nat.log2 (m.provedTheorems + 1)` | `nat_log2(proved_theorems + 1)` (`0 if x <= 1 else x.bit_length() - 1`) | `natLog2(provedTheorems + 1)` | Exact $\lfloor \log_2(P + 1) \rfloor$ avoiding IEEE-754 `log10` floats |
| `fvtai` | `compute_entity_scores(e)["fvtai"]` | `computeEntityScores(e).fvtai` | Formal Verification & TCB Assurance Index in tenths `[0..1000]` |
| `rsei` | `compute_entity_scores(e)["rsei"]` | `computeEntityScores(e).rsei` | Research Software Engineering & Provenance Index in tenths `[0..1000]` |
| `rcti` | `compute_entity_scores(e)["rcti"]` | `computeEntityScores(e).rcti` | Raw External Catalog Throughput Index in tenths `[0..1000]` |
| `ormec1000 m wA wF wR wC` | `ormec1000(s, wA, wF, wR, wC)` | `computeOrmec1000(s, w)` | $w_A \cdot \mathrm{ASOI} + w_F \cdot \mathrm{FVTAI} + w_R \cdot \mathrm{RSEI} + w_C \cdot \mathrm{RCTI} \in [0..100000]$ |
| `othernesMetrics` + `ltsBenchmarks` (14) | `data/scorecard.json["entities"]` (`15` entries) | `scorecard.entities` | Bit-identical raw counts verified by `test_lean_definitions_and_scores_parity_with_json` |
| `ltsTotalProofs`, `ltsTotalPoints`, `ltsCount*`, `ltsPts*`, `ltsOpenReview*`, `ltsArxiv*`, `ltsWp*`, `ltsComm*`, `ltsPolarity*` | `data/scorecard.json["lts_ledger"]` | `scorecard.lts_ledger` | Exact pinned Dec 5 `lefttosolve.com` ledger snapshot |

## 2. Theorem Correspondence & Kernel Axiom Footprints (`AXIOMS_VERBATIM.txt`)

Every theorem below is verified by `lake build --wfail`, `leanchecker --fresh` (`Right2SolveScoring` & `Solution`), `leanchecker-paranoid --fresh Solution`, and `lake env lean VerifyAxioms.lean`; additionally, `leanexport Solution` exports the 6 `Solution` Palomar theorem targets (`p01`–`p06`, which bundle the full suite) to `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`. **All 48 audited declarations use ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.**

| White Paper / Claim | Lean Theorem Identifier | Exact Formal Scope Verified | Verified Axioms |
|---|---|---|---|
| **Universal Bounds** | `fidelityPts_le_200`, `asoi_le_1000`, `fvtai_le_1000`, `rsei_le_1000`, `rcti_le_1000`, `ormec1000_le_100000` | $\forall m$ valid, sub-indices $\le 1000$ and $\forall w_A+w_F+w_R+w_C = 100$, $\mathrm{ORMEC}_{1000} \le 100{,}000$ | `[propext, Quot.sound]` |
| **Monotonicity** | `nat_log2_mono`, `asoi_mono_pdfs`, `fvtai_mono_kernels`, `fvtai_mono_theorems`, `rsei_mono_oracles`, `rcti_mono_raw` | Componentwise non-decreasing in PDFs, kernels, `provedTheorems` via `Nat.log2`, oracle languages, and raw catalog proofs | `[propext, Quot.sound]` |
| **Exact Scores (15 Entities)** | `othernes_scores_exact`, `lts_benchmarks_scores_exact` | Exact equality `(1000, 939, 984, 37, 83325)` for `0thernes` and all 14 LTS benchmark leaders matching `data/scorecard.json` | `[]` (**ZERO axioms**) |
| **Baseline Dominance (`C01`)** | `othernes_beats_all_standard`, `othernes_gt_3x_all_standard` | $\forall e \in \mathrm{ltsBenchmarks}$ at `(30, 30, 25, 15)`: $\mathrm{ORMEC}_{1000}(e) < 83325$ and $3 \cdot \mathrm{ORMEC}_{1000}(e) < 83325$ | `[propext, Quot.sound]` |
| **Simplex Dominance (`C01`)** | `simplex_dominance_sufficient`, `componentwise_strict_dominance`, `othernes_dominates_simplex_le50` | $\forall w_A,w_F,w_R,w_C \in \mathbb{N}$ with sum $100$ and $w_C \le 50$, $\forall e \in \mathrm{ltsBenchmarks}$, `0thernes` strictly dominates $e$ | `[propext, Quot.sound]` |
| **Ledger Conservation (`C03`)** | `lts_total_proofs_eq`, `lts_total_points_eq`, `lts_open_review_total_eq`, `lts_daily_velocity_conservation`, `lts_polarity_and_community_conservation` | Exact sums `35,558` PRs, `954,140` points, `9,366` open-review items, `838` community-review items | `[]` (**ZERO axioms**) |
| **Noise Lower Bounds (`C03`)** | `lts_non_confirmed_points_gt_871_per_mille`, `lts_flagged_gt_230_per_mille`, `lts_arxiv_non_novel_gt_944_per_mille`, `lts_wikipedia_zero_confirmed` | Non-confirmed points $> 87.1\%$, open-review flagged $> 23.0\%$, arXiv non-novel $> 94.4\%$, Wikipedia confirmed $= 0$ of $56$ | `[]` (**ZERO axioms**) |
| **Non-Vacuity Suite** | `NonVacuity.nonvac_*` (7 theorems) | Concrete inhabitants for admissible weights, `validBounds` across all 15 entities, zero-denominator edge cases, and non-empty cohort (`length = 14`) | `[]` / `[propext, Quot.sound]` |
| **Honest Crossover (`C04`)** | `AdversarialTests.jleguina_beats_othernes_at_pure_rcti`, `marcusbuffett_beats_othernes_at_pure_rcti` | At `wC = 100`, `jleguina` (`71,900`) and `marcusbuffett` (`71,600`) strictly beat `0thernes` (`3,700`) | `[]` (**ZERO axioms**) |
| **Sharpness & Tightness** | `not_simplex_dominance_at_wC_51`, `not_simplex_dominance_at_wC_100`, `refute_asoi_tighter_cap_999`, `refute_ormec_tighter_cap_99999`, `refute_lts_all_positive_fidelity` | Formal refutations proving `wC <= 50` is sharp (flips at `wC = 51`, `(0, 49, 0, 51)`), caps `1000` / `100000` are tight, and `AndrewG179` has `fidelityPts = 0` | `[propext, Quot.sound]` |
| **Palomar Targets (`6/6`)** | `Right2SolveScoring.Palomar.p01`..`p06` (`Challenge.lean` ↔ `Solution.lean`) | Bundled challenge/solution specifications matching `comparator.json` with `permitted_axioms = ["propext", "Quot.sound"]` | `[]` / `[propext, Quot.sound]` |

## 3. Explicit Non-Formalized Scope (Honest Boundary)

The Lean 4.35.0 kernel certifies only the deterministic mathematical scoring rubric, simplex inequality, ledger arithmetic, non-vacuity, and sharp crossover boundaries over `EntityMetrics` and pinned ledger constants. The following empirical components reside outside Lean and are verified by dedicated Python/TypeScript/Playwright harnesses:
1. Raw data extraction from `0thernes-research-archive` and pinned `lefttosolve.com` JSON dumps (`scripts/build_datasets.py`, `data/RAW_EVIDENCE_MANIFEST.sha256`).
2. Passive HTTP/TLS forensic captures and live polling (`scripts/capture_web_forensics.py`, `/api/live-delta`, `/api/web-forensics`).
3. Differential parity in TypeScript, Next.js security headers, and visual rendering (`web/`).
4. Mega-Atlas / Millennium grand problem status (`0 / 2,000` retired; no peer review claimed).
