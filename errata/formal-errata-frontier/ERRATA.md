<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Errata Register (`ERRATA.md`)

## Part I — Upstream Left to Solve Errata Audited by This Repository (`E1`–`E9`)
Full SHA-256-locked records are stored in [`data/lts_evidence/errata_corpus.json`](data/lts_evidence/errata_corpus.json) and verbatim fixtures in `data/lts_evidence/fixtures/*.lean` (pinned to `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319`).

- **`E1` (`bug`, Critical):** `statements/opg-order-invariant-queries.lean:38` — `letI := order; xs 0 < xs 1` shadowed by `Fin.instLT`. Repaired in `LTSFormalErrata.OrderInvariantRepair`.
- **`E2` (`hole`, Critical):** `statements/wpc-hilbert-twelfth-problem.lean` — `Prop` data fields in `AnalyticGenerator` solved in 229 B via `True.intro`. Analyzed & anchored in `LTSFormalErrata.PolarityCollapse`.
- **`E3` (`hole`, Critical):** `statements/wpc-final-state-conjecture.lean` — unconstrained `evolvesTo` refuted in 311 B via `fun _ _ => False`. Analyzed & repaired in `LTSFormalErrata.PolarityCollapse`.
- **`E4` (`bug`, High):** `statements/wp-manin-conjecture.lean` — missing `2 ≤ n` permits `n = 1, d = 1` singleton. Repaired in `LTSFormalErrata.ManinRepair`.
- **`E5` (`gap`, High):** `statements/wp-bost-conjecture.lean` — missing `T1`/`T2` separation permits indiscrete `TwoPt`. Repaired in `LTSFormalErrata.BostTopologyRepair`.
- **`E6` (`bug`, High):** `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean` — `j + 1 % n ≠ i` parses as `j + (1 % n) ≠ i`, vacuously refuting all `n ≥ 3` polygons. Repaired in `LTSFormalErrata.HolyhedronRepair`.
- **`E7` (`hole`, Critical):** `tools/lint.py` L621–685 — inline modus-ponens bypass across 24 live `@Oceanswave` reductions targeting 5/7 Clay Millennium Problems. Proved & patched in `LTSFormalErrata.LintAndPlaceholderSoundness` + `scripts/lts_lint_patch.py`.
- **`E8` (`error`, High):** `tools/lint.py` L418 (only 3/229 placeholders guarded), `aist-optimal-komlos-constant` restatement, and `/papers` 404 link to `proofs/opg-alexas-conjecture-on-primality.lean`.
- **`E9` (`error`, Medium):** `KoaOkano/Theorems-My-Chat-PRoved` (8 unflagged LTS-flagged OEIS proofs) and empty `lefttosolve.com/physics`. Upgraded in `LTSFormalErrata.QuantumAuditBridge`.

## Part II — Self-Errata for `lts-formal-errata-frontier`
No post-release errata have been reported for `v1.0.0`. If you discover any mathematical, formal, or factual defect in this repository or monograph, please open an issue using `.github/ISSUE_TEMPLATE/` or email `0_0@0thernes.art`; all confirmed corrections will be logged transparently here.
