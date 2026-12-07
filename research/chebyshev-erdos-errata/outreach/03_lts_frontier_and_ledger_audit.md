# Frontier API & Review Ledger Integrity Report (`wiki.lefttosolve.com`, `open_review.json`, `community_review.json`)

- **Snapshot Date:** 2026-12-06 (pinned to `open-math-agents` commit `bbb6516520f25cab040f7d79443838f3ec29202c` and live `/api/frontier` JSON)
- **Finding Classifications (R7):** `bug` (22 live `openNeeded = 0` unsolved problems), `conflict` (`mo-172723` same-day cross-ledger contradiction), `error` (129 local filesystem path leaks), `issue` (review ledger defect/non-novelty rates)

## 1. Live `wiki.lefttosolve.com/api/frontier` `openNeeded = 0` Defect (`bug`)
Querying `https://wiki.lefttosolve.com/api/frontier` on 2026-12-06 returned **22 unsolved open problems** with `openNeeded = 0`, including:
- `ComplexityTheory.P_ne_NP`
- `Erdos101.erdos_101`
- `Erdos20.erdos_20`
- `SumnerUniversalTournamentConjecture.sumner_conjecture`
- `FlintCooksonHills.cookson_hills_series_converges`
- `wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum`
- `mo-499750`, `erdos-558`, `oeis-a094960`, `oeis-a239622` (plus 12 additional entries recorded verbatim in `data/lts_forensic_audit_summary.json`).

In `lean/LtsChebyshevErdos/VerifierSoundness.lean` (`soundOpenNeeded_eq_zero_iff`), we formalize the exact invariant that `openNeeded` must equal `0` if and only if every required branch in the reduction tree is closed and verified.

## 2. Same-Day Cross-Ledger Contradiction on `mo-172723` (`conflict`)
Cross-checking `open_review.json` against `community_review.json` reveals an exact status contradiction on **`mo-172723`** dated `2026-12-02`:
- `open_review.json` places `mo-172723` in **`flagged`** (defective/disputed).
- `community_review.json` places `mo-172723` in **`checked`** (cleared).
Recommended fix: enforce a single canonical source of truth or automated CI consistency check asserting `set(open_review.flagged) & set(community_review.checked) == set()`.

## 3. Local Filesystem Path Leaks in Public `open_review.json` (`error`)
A deterministic regex scan of public `open_review.json` finds **129 occurrences** of local agent/developer paths matching `/home/user/` or `/tmp/claude-0/`. We recommend sanitizing review notes before publication to strip local runner directories.

## 4. Quantitative Summary of `open_review.json` (9,835 Unique Reviewed Entries)
Across all **9,835** disjoint entries (`confirmed`: 3,099; `flagged`: 2,167; `known`: 4,569; overlaps: 0):
- **Overall flagged or already-known:** **6,736 / 9,835 (68.49%)**
- **Non-OEIS aggregate:** **2,812 / 3,192 (88.10%)**
  - Wikipedia: 56 / 56 (**100.00%**)
  - Erdős: 182 / 193 (**94.30%**)
  - arXiv: 479 / 509 (**94.11%**)
  - Open Problem Garden: 88 / 97 (**90.72%**)
  - MathStackExchange: 157 / 175 (**89.71%**)
  - MathOverflow: 1,737 / 2,023 (**85.86%**)
  - OEIS: 3,924 / 6,643 (**59.07%**)

These numbers reinforce the value of stronger pre-merge statement-fidelity checks and literature/known-result screening before agent proof-search compute is expended.
