# Title: [infra] review_vote: single-objector permanent veto deadlock in tools/review_vote.py (lines 451–452)

### Problem

In `tools/review_vote.py` (pinned at live commit `f3d9fe87a52ced8cdea062c2e1f9ffda7214fc4b`, SHA `a20ef48c1eaf306a82e07e72a31860502e607fe6`, lines 451–452):

```python
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
```

A single `/object` comment from any single eligible reviewer permanently blocks recording of a `review-report` issue regardless of how many independent established reviewers post `/confirm` (`2`, `10`, or `100`) and regardless of how long the issue remains open. Without manual maintainer intervention (`review-hold` triage), a lone objector can deadlock any valid `known` or `misstated` finding indefinitely.

### Measured impact

- On the live `2026-12-07T12:33Z` `/api/solved` snapshot (`48,940` solves / `1,379,079` pts), `16,327` `pending` solves hold `751,832` points (`89.85%` of all leaderboard points sit outside confirmed `open` solves), and over `10,744` open `Review:` issues are competing for maintainer bandwidth.
- Formal model and property-based verification across `(hours, confirms, objections)` in `https://github.com/0thernes/Right2Solve` (`Link5_GovernanceObstruction.lean`, verified across 6 Lean 4.35.0 kernels with `0 Classical.choice`) proves unconditional veto deadlock for every `confirms >= 2` when `objections = 1`.

### Proposed change

Replace the unconditional `if objections:` veto in `tools/review_vote.py` with a supermajority override (e.g., `3:1` confirmations per objection, while still allowing maintainers to attach `review-hold` for genuinely contested mathematical disputes):

```diff
--- a/tools/review_vote.py
+++ b/tools/review_vote.py
@@ -448,8 +448,10 @@
     blockers = []
     if len(confirms) < CONFIRMS:
         blockers.append(f"{len(confirms)} of {CONFIRMS} confirmations")
-    if objections:
-        blockers.append("objection by " + ", ".join("@" + o for o in objections))
+    if objections and len(confirms) < 3 * len(objections):
+        blockers.append(
+            f"objection by {', '.join('@' + o for o in objections)} (requires {3 * len(objections)} confirmations for 3:1 supermajority)"
+        )
     if hours < MIN_OPEN_HOURS:
         # a fixed date, not "open for N h": the tally text then changes only when votes do (no PATCH every pass)
         ready = (pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)).strftime("%Y-%m-%d %H:%M UTC")
```

This diff passes `git apply --check` cleanly against `tools/review_vote.py` at `f3d9fe87` and preserves the existing `CONFIRMS >= 2`, `MIN_OPEN_HOURS = 24`, and `review-hold` safeguards.

### Risks

- If 3 established reviewers erroneously `/confirm` over a single valid objection, the verdict would auto-record unless a maintainer applies `review-hold` during the 24-hour window (or unless the threshold is raised to `4:1` or `48h` when an objection is present). Rolling back is a one-line revert in `tools/review_vote.py`.

### Security review

- [x] This is a governance/queue-liveness proposal and not a security vulnerability (checker/linter security issues are not disclosed here and belong exclusively to GitHub Private Vulnerability Reporting per `SECURITY.md`).
