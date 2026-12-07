### Problem or step id

mo-427161 (also mo-260379; systematic open_review.json StackExchange drift audit)

### Finding

The problem was already settled elsewhere (paper, OEIS, MathOverflow, earlier proof)

### Pull request concerned (if any)

#26551 (also #35403 for mo-260379)

### Evidence

We ran a live StackExchange API v2.3 cross-check across all 304 confirmed-open MathOverflow (`286`) and Math.SE (`18`) targets in `content/open_review.json` and the 2026-12-07T12:29:33Z `/api/solved` ledger (frozen in `data/forensic_evidence_2026_12_06.json`, SHA-256 verified):

- **56 of 286 (`19.58%`)** confirmed MathOverflow targets (59 total MO+MSE by Dec 7, 57 pre-LTS) already have at least one posted answer on MathOverflow/Math.SE.
- Verified metadata discrepancies where `open_review.json` erroneously states *"no answers"* despite multi-year answered threads:
  - **`mo-260379` (`#35403`, `@MMexicann`, 62 pts):** `open_review.json` notes *"no answers"*, whereas StackExchange API reports **3 answers** posted since June 2017 (`max_score = 9`).
  - **`mo-427161` (`#26551`, `@ivillar`, 62 pts):** `open_review.json` notes no answers, whereas StackExchange API reports **2 answers** posted since July 2022 (`max_score = 2`).
- **Explicit False-Positive Exclusions (Rule R6 Verification Discipline):** We manually inspected answer bodies and comment threads to avoid false positives:
  - `mo-266659` is **excluded** because its 2017 answer predated a question revision adding the hypothesis $pf = qe = 0$.
  - `mo-371684` (`#26530`) is **excluded** from claiming an already-valid answer because comments on the 2020 MathOverflow thread challenge the posted answer; it warrants human triage rather than an automatic `already settled` flip.

**Suggested Improvement:** Add an automated periodic StackExchange API `answer_count` check to the `open_review.json` triage script so answered questions are surfaced for human review instead of carrying stale `"no answers"` notes.

Full reproducible JSON snapshot & SHA-256 manifest:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
