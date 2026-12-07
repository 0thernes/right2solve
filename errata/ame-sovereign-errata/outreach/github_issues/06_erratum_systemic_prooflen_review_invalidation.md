# Systemic Enhancement: Invalidate or Pin `open_review.json` on Shortest-Proof Replacements

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Affected Files:** `tools/prooflen.py`, `content/open_review.json`, CI review workflow
- **Confirmed Examples:** `mo-107437` (PR #35021), `oeis-a357127` (PR #24312), `mo-217457` (PR #28432), `mo-463783` (PR #33235, `@RiverMint78`, `@Cameron-Lyons`, `@rexmhall09`, `@rodolfoquint`)
- **Audit Taxonomy Class:** `problem` (systemic governance mismatch between golfing automation and human review persistence)

## Root Cause
When a human reviewer audits a proof and records `"confirmed"` in `content/open_review.json`, the JSON entry stores a PR number and prose note describing the mathematical construction, but does not pin the Git blob SHA-256 of the reviewed proof file. Subsequent shortest-proof PRs passing `tools/prooflen.py` (5% and 20 chars shorter) overwrite the proof file without re-queuing review—allowing shorter degenerate witnesses to silently replace reviewed constructions while keeping the `"confirmed"` badge and now-inaccurate review prose.

## Constructive Proposal
1. Record `"proof_sha256"` inside each `content/open_review.json` `"confirmed"` entry.
2. In CI, if a PR modifies a `"confirmed"` proof file, automatically label `needs-re-review` (or prevent auto-merge of shortest-proof replacements on `"confirmed"` entries without reviewer approval).
