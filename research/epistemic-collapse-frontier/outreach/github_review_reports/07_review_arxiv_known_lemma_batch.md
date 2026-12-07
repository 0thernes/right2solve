# LTS Systemic Review Report — Batch of Explicit Already-Proved Lemmas in Pending `arxiv-*` Queue (`61,227` Points Across `1,018` Unreviewed Proofs)

- **Pinned Upstream Commit:** `703e2bea58a9db0719815619f7453cbea350677a` (`2026-12-07T08:22:34Z`)
- **Scope:** Cross-filtering the 42,934-row ledger against live `content/open_review.json` and `content/community_review.json` at `703e2bea` reveals **`1,018` still-unreviewed pending `arxiv-*` proofs holding `61,227` leaderboard points**.
- **Empirical Audit Sample:** Out of `116` fetched live prestige pending statements, **`64 / 116` (`55.17%`)** explicitly name an already-proved Lemma, Proposition, Remark, or textbook equation in their own statement header!

## Representative Verified Cases (SHA-256 Frozen in `data/lts_2026_12_07_snapshot/fixtures/`)

| Problem ID | Pending Pts | Handle | PR / Ref | Statement Header / Proof Defect | Recommended Status |
|---|---:|---|---|---|---|
| `arxiv-1908.01366` | 56 | `@faddat` | PR #206699 | 5-line wrapper around Mathlib's `Over.mapPullbackAdj` | `known` |
| `arxiv-2404.06333` | 59 | `@faddat` | `r/19047` | Elementary arithmetic identity `(1/2) * 8 * (1/12) = 1/3` | `known` |
| `arxiv-2010.08343` | 57 | `@faddat` | PR #206804 | Standard linear-code `[I \| A]` parity-check identity | `known` |
| `arxiv-2601.07453` | 60 | `@faddat` | PR #207202 | Standard Gaussian Fourier transform identity | `known` |
| `arxiv-2605.06845` | 60 | `@kaceymon` | PR #206863 | Explicitly labeled Appendix B Lemma 11 (proved in source paper) | `known` |
| `arxiv-2511.16208` | 60 | `@faddat` | `r/19143` | Direct textbook Markov inequality | `known` |
| `arxiv-2302.14043` | 59 | `@faddat` | PR #207200 | Already-proved lemma from source paper | `known` |
| `arxiv-1801.04636` | 56 | `@kaceymon` | PR #206948 | Already-proved lemma from source paper | `known` |
| `arxiv-1801.07200` | 56 | `@kaceymon` | PR #206080 | Already-proved lemma from source paper | `known` |
| `arxiv-2509.03045` | 60 | `@faddat` | PR #207378 | Already-proved lemma from source paper | `known` |

## Constructive Governance Recommendations
1. Place all `pending` points in **escrow** (`escrowPendingPts`) rather than counting them toward public leaderboard open-problem totals before community review (`Link5.repaired_governance_soundness`).
2. Add an automated statement-ingestion pre-filter flagging `arxiv-*` statements whose docstrings cite `Lemma`, `Proposition`, `Remark`, `Theorem`, or `Appendix` without an explicit `Conjecture` / `Open Problem` anchor.
3. Patch `tools/review_vote.py` so a single `/object` cannot deadlock review batches indefinitely (`3:1` supermajority rule in `outreach/patches/03_review_vote_supermajority.patch`).

---
*Submitted constructively by Alexander Stephen Donahue (`Right2Solve`, ORCID `0009-0006-8168-9648`).*
