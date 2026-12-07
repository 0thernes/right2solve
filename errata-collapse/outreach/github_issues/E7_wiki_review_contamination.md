<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Review & Pipeline Consistency Report (E7): Flagged Problems Served as Solved on Live Wiki and `mo-172723` Contradiction

- **Target commit:** `c9fb3b6d83a450096f4325113516a49ad83bf59a` (2026-12-06)
- **Surfaces:** `lefttosolve2/open-math-agents` (`content/open_review.json`, `content/community_review.json`, `tools/audit_solved.txt`) and `wiki.lefttosolve.com`

## Observed Inconsistencies (SHA-256 Verified)

1. **Cross-review contradiction (`mo-172723`):**
   - `content/open_review.json`: `flagged`
   - `content/community_review.json`: `checked`
   - `https://wiki.lefttosolve.com/api/problem/mo-172723?limit=20`: served live as `progress: {"open": 0, "solved": 1, "closed": true}`
2. **Flagged problems still merged on `main` and served as solved on `wiki.lefttosolve.com`:**
   - Out of `2,167` problems marked `flagged` in `content/open_review.json`, **`1,786` (82.4%)** still have merged proof or reduction files on `main` and **`2,142` (98.8%)** still have merged statement files on `main`.
   - Live API verification confirms that already-flagged problems such as `erdos-1011` and `oeis-a022292` are still returned as `closed: true, solved: 1` without a flagged-statement banner.
3. **Stale audit coverage (`tools/audit_solved.txt`):**
   - `tools/audit_solved.txt` contains `560` non-empty lines (`1.17%` of `47,813` merged `.lean` proof files).

## Recommended Remediation

1. Surface `open_review.json` `flagged` status prominently in `wiki.lefttosolve.com` API responses and UI (`closed: false` / explicit `flagged` badge) so flagged statement-fidelity failures are not presented as solved open problems.
2. Reconcile `community_review.json` against `open_review.json` whenever `open_review.json` marks an entry `flagged` (starting with `mo-172723`).
3. Periodically refresh `tools/audit_solved.txt` across all merged proofs after linter/checker updates.

Respectfully submitted by Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
