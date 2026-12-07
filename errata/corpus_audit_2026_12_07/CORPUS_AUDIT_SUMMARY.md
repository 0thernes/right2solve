<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Exhaustive Live Left to Solve Corpus Audit (`2026-12-07`, OMA `9db35619ffed`)

- **Audited Commit:** `lefttosolve2/open-math-agents@9db35619ffed296f7d6feac02667428f597e31d8` (`2026-12-06 11:39:08 +0000`)
- **Scanned Artifacts:** `827` proofs (`proofs/*.lean`), `625` local statements, `121` reductions, `1` paper write-ups, `0` physics proofs.
- **`open_review.json` Totals:** `3099` confirmed, `2167` flagged, `4569` known (`9835` reviewed).
- **`community_review.json` Totals:** `243` flagged, `557` known, `38` checked awaiting sign-off.
- **High-Confidence Unflagged Proof Defects (`severity >= 5`):** **`88`**
- **Maintainer-Confirmed / Community-Checked Proofs Triggering Structural Flags (`severity >= 3`):** **`197`**
- **Reductions Exceeding 950-Char Wiki Truncation Cutoff:** **`121 / 121`**
- **Dead Proof Links Inside `content/papers/`:** `0`

## Proof Verdict Breakdown Across All `proofs/*.lean`

| Verdict Bucket | Proof Files |
| :--- | ---: |
| `maintainer_confirmed` | 719 |
| `pending_unreviewed` | 54 |
| `maintainer_known` | 33 |
| `maintainer_flagged` | 20 |
| `community_checked_awaiting_signoff` | 1 |

## Top 25 High-Confidence Unflagged Findings (Ranked by Severity)

| Problem ID | Verdict | Lines | Severity | Triggered Reasons |
| :--- | :--- | ---: | ---: | :--- |
| `arxiv-2606.27961` | `maintainer_confirmed` | 4661 | 14 | Or.inr disproof using degenerate 0/empty witness; Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `mo-309804` | `maintainer_confirmed` | 3797 | 14 | Or.inr disproof using degenerate 0/empty witness; sSup/iSup/Nat.find default-value hazard in statement; Nat truncating subtraction in disproved statement |
| `arxiv-1805.00840` | `maintainer_confirmed` | 2415 | 12 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result; Set.ncard infinite-set zero-default hazard in statement |
| `Erdos344.erdos_344.variants.sqrt_two` | `maintainer_confirmed` | 4169 | 11 | Or.inr disproof using degenerate 0/empty witness; proof header/comments explicitly cite prior art / known result |
| `arxiv-2212.03100` | `maintainer_confirmed` | 258 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `arxiv-2404.06445` | `maintainer_confirmed` | 179 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a004215` | `maintainer_confirmed` | 1653 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178296` | `maintainer_confirmed` | 816 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178297` | `maintainer_confirmed` | 836 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178298` | `maintainer_confirmed` | 884 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178299` | `maintainer_confirmed` | 1212 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178351` | `maintainer_confirmed` | 1194 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178353` | `maintainer_confirmed` | 1475 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a387471` | `maintainer_confirmed` | 957 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `Erdos344.erdos_344.variants.sqrt_two.R1.H2` | `pending_unreviewed` | 4185 | 11 | Or.inr disproof using degenerate 0/empty witness; proof header/comments explicitly cite prior art / known result |
| `arxiv-1804.09594` | `maintainer_confirmed` | 3223 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `mo-356488` | `maintainer_confirmed` | 744 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `oeis-a256132` | `maintainer_confirmed` | 1168 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `oeis-a210529` | `maintainer_confirmed` | 12 | 9 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement; ultra-short proof (12 lines) on non-flagged problem |
| `mo-366302` | `maintainer_confirmed` | 6296 | 8 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result |
| `oeis-a321152` | `maintainer_confirmed` | 4687 | 8 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result |
| `Erdos876.erdos_876.parts.i` | `pending_unreviewed` | 7871 | 8 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result |
| `arxiv-1808.05576` | `maintainer_confirmed` | 2002 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-1912.11230` | `maintainer_confirmed` | 1508 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-2008.08020` | `maintainer_confirmed` | 86 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |

## Confirmed / Community-Checked Proofs Triggering Flags (Top 25)

| Problem ID | Verdict | Lines | Severity | Triggered Reasons |
| :--- | :--- | ---: | ---: | :--- |
| `arxiv-2606.27961` | `maintainer_confirmed` | 4661 | 14 | Or.inr disproof using degenerate 0/empty witness; Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `mo-309804` | `maintainer_confirmed` | 3797 | 14 | Or.inr disproof using degenerate 0/empty witness; sSup/iSup/Nat.find default-value hazard in statement; Nat truncating subtraction in disproved statement |
| `arxiv-1805.00840` | `maintainer_confirmed` | 2415 | 12 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result; Set.ncard infinite-set zero-default hazard in statement |
| `Erdos344.erdos_344.variants.sqrt_two` | `maintainer_confirmed` | 4169 | 11 | Or.inr disproof using degenerate 0/empty witness; proof header/comments explicitly cite prior art / known result |
| `arxiv-2212.03100` | `maintainer_confirmed` | 258 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `arxiv-2404.06445` | `maintainer_confirmed` | 179 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a004215` | `maintainer_confirmed` | 1653 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178296` | `maintainer_confirmed` | 816 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178297` | `maintainer_confirmed` | 836 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178298` | `maintainer_confirmed` | 884 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178299` | `maintainer_confirmed` | 1212 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178351` | `maintainer_confirmed` | 1194 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a178353` | `maintainer_confirmed` | 1475 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `oeis-a387471` | `maintainer_confirmed` | 957 | 11 | Or.inr disproof branch (requires hypothesis-fidelity verification); Set.ncard infinite-set zero-default hazard in statement; Nat truncating subtraction in disproved statement |
| `arxiv-1804.09594` | `maintainer_confirmed` | 3223 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `mo-356488` | `maintainer_confirmed` | 744 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `oeis-a256132` | `maintainer_confirmed` | 1168 | 10 | Or.inr disproof using degenerate 0/empty witness; Nat truncating subtraction in disproved statement |
| `oeis-a210529` | `maintainer_confirmed` | 12 | 9 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement; ultra-short proof (12 lines) on non-flagged problem |
| `mo-366302` | `maintainer_confirmed` | 6296 | 8 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result |
| `oeis-a321152` | `maintainer_confirmed` | 4687 | 8 | Or.inr disproof branch (requires hypothesis-fidelity verification); proof header/comments explicitly cite prior art / known result |
| `arxiv-1808.05576` | `maintainer_confirmed` | 2002 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-1912.11230` | `maintainer_confirmed` | 1508 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-2008.08020` | `maintainer_confirmed` | 86 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-2306.00243` | `maintainer_confirmed` | 191 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
| `arxiv-2606.16828` | `maintainer_confirmed` | 1262 | 7 | Or.inr disproof branch (requires hypothesis-fidelity verification); Nat truncating subtraction in disproved statement |
