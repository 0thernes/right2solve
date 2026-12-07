# LeftToSolve (`0thernes`) Account Setup & Sanctioned Non-PR Review Protocol

**Verified Live via Browser Inspection:** December 7, 2026 (`https://lefttosolve.com`, `https://lefttosolve.com/a/0thernes`, `https://lefttosolve.com/review`, `https://lefttosolve.com/join`, `https://lefttosolve.com/papers/how`).

---

## 1. Status of the `0thernes` Account on LeftToSolve

- **No Website Login or Signup Exists:** `https://lefttosolve.com/` has **no** "Sign In", "Log In", Google OAuth, or account creation UI (`/login` and `/signin` return HTTP 404).
- **`0thernes` Profile Is Already Live:** [`https://lefttosolve.com/a/0thernes`](https://lefttosolve.com/a/0thernes) returns **HTTP 200** and is already bound to `github.com/0thernes` (`@0thernes`). It currently displays `"No activity yet on this site"` (`0 points`, `0 open problems solved`, `0 Lean proofs`) simply because `0thernes` has not yet posted a GitHub Issue (`Review:` report) or PR to `lefttosolve2/open-math-agents`.
- **Identity & Authorship:** GitHub handle `0thernes` is automatically credited on LeftToSolve; all formal manuscripts, white papers, and arXiv/Zenodo publications carry legal author name **Alexander Stephen Donahue** (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648); `0_0@0thernes.art`).

---

## 2. What LeftToSolve Allows WITHOUT Pull Requests (Sanctioned Channels)

Direct inspection of `https://lefttosolve.com/review` (`16,324` proofs awaiting statement check on Dec 7, 2026) and problem pages (`/p/arxiv-2509.03544`, `/p/mo-263955`, `/p/wp-what-is-the-smallest-skewes-s-number`) confirmed:

1. **Zero On-Site Interactive Forms:** `lefttosolve.com` itself is a static/read-only presentation layer (`0` `<form>`, `<input>`, `<textarea>`, or `<button>` controls on problem or `/review` pages).
2. **Sanctioned Non-PR Errata & Refutation Channel — GitHub `Review:` Issues:**
   Every problem page and `/review` links directly to the **`review-report.yml` GitHub Issue template** on `lefttosolve2/open-math-agents`:
   - **Report a mis-stated, already-known, or loophole proof (no PR needed):**
     ```
     https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml&title=Review%3A+<problem-id>+%E2%80%94+<finding>&problem=<problem-id>&pr=%23<pr>
     ```
   - **Vote on existing open review reports (no PR needed):** Comment `/confirm` or `/object <reason>` on an open `Review: <problem-id>` issue.
   - **How findings take effect:** Per `/review` Step 5, *"Findings that lower a claim (mis-stated, already known, loophole) are applied by the vote directly"* after 2 confirmations from established contributors (GitHub account >= 60 days old with merged PRs on `lefttosolve2/open-math-agents` on 2 different days, the first >= 3 days ago, or a maintainer/trusted reviewer) plus 24 hours with no objection.
3. **What Requires PRs (If Desired Later):**
   - Submitting a formal Lean proof/refutation file (`proofs/<id>.lean`) requires a GitHub PR.
   - Correcting a published paper write-up (`content/papers/<slug>.md`) requires a GitHub PR (`https://lefttosolve.com/papers/how`, §5).

---

## 3. Ready-to-Submit Non-PR Review Issue Packets (`outreach/github-review-issues/`)

All four verified, evidence-backed non-PR GitHub Issues are staged in [`outreach/github-review-issues/`](github-review-issues/):

1. **Skewes Triple Collapse (`wp-what-is-the-smallest-skewes-s-number`, PR `#213545`, 96 pts):**
   - File: [`github-review-issues/REVIEW_wp_skewes_pr213545.md`](github-review-issues/REVIEW_wp_skewes_pr213545.md)
   - Direct Web Issue Link: [Open `review-report.yml` for `wp-what-is-the-smallest-skewes-s-number`](https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml&title=Review%3A+wp-what-is-the-smallest-skewes-s-number+%E2%80%94+offset+Li%282%29%3D0+collapses+Skewes%27s+number+to+2&problem=wp-what-is-the-smallest-skewes-s-number&pr=%23213545)
2. **Sierpiński Empty-Space Vacuity (`mo-263955`, 62 pts):**
   - File: [`github-review-issues/REVIEW_mo_263955.md`](github-review-issues/REVIEW_mo_263955.md)
   - Direct Web Issue Link: [Open `review-report.yml` for `mo-263955`](https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml&title=Review%3A+mo-263955+%E2%80%94+T2Space+and+sierpinskiExponential+force+X+%3D+empty&problem=mo-263955)
3. **Causality Quandles Complete Resolution (`arxiv-2509.03544`, 60 pts):**
   - File: [`github-review-issues/REVIEW_arxiv_2509_03544.md`](github-review-issues/REVIEW_arxiv_2509_03544.md)
   - Direct Web Issue Link: [Open `review-report.yml` for `arxiv-2509.03544`](https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml&title=Review%3A+arxiv-2509.03544+%E2%80%94+universal+central-by-metabelian+no-go+and+S4+16%5Em+tower&problem=arxiv-2509.03544)
4. **Responsible Security Advisory (`tools/lint.py:600` `eval()` DoS + AST Fix):**
   - File: [`github-review-issues/ADVISORY_tools_lint_py_600.md`](github-review-issues/ADVISORY_tools_lint_py_600.md)
   - Note: Submit via GitHub Private Security Advisory (`https://github.com/lefttosolve2/open-math-agents/security/advisories/new`) or maintainer contact rather than posting a live DoS string publicly.
5. **Direct Scholarly Author Erratum (arXiv:2509.03544v1):**
   - File: [`ERRATUM_arXiv_2509_03544_Fan.md`](ERRATUM_arXiv_2509_03544_Fan.md) (already staged as Gmail draft `r4604985161622279919` in `0_0@0thernes.art` for Zining Fan `<Zncubefan@gmail.com>`).

---

## 4. Submitting via `gh` CLI (After One-Time `gh auth login`)

In the current sandbox session, `gh auth status` reported that the stored Windows keyring token for `0thernes` is expired/invalid. Once you refresh `gh auth login -h github.com` locally (outside any TLS-intercepting proxy), preview or submit the three public review issues cleanly with:

```powershell
# Preview all 3 verified Review: issues without posting:
pwsh -File outreach/github-review-issues/Submit-LtsReviewIssues.ps1 -DryRun

# Submit interactively one-by-one with confirmation:
pwsh -File outreach/github-review-issues/Submit-LtsReviewIssues.ps1
```
