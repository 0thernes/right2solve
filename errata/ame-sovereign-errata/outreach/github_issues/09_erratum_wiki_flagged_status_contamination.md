# Wiki Bug Report: `flagged` Problems Surfaced as Solved on `wiki.lefttosolve.com`

- **Target Surface:** `https://wiki.lefttosolve.com` vs. `content/open_review.json` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Audit Taxonomy Class:** `conflict` (cross-site status desynchronization)

## Finding
`content/open_review.json` currently flags `2,167` of `9,835` reviewed entries (22.0%) as `"flagged"` ("the formal statement does not say what the problem says, so the open problem is not solved"). However, on `wiki.lefttosolve.com`, audited flagged entries continue to display as `"solved"` / `"proved"` without surfacing the `"flagged"` status from `open_review.json`.

## Constructive Proposal
Join `content/open_review.json` (`confirmed`, `flagged`, `known`) during the wiki index build so flagged problems clearly render a `flagged (statement defect)` badge and are excluded from solved counts.
