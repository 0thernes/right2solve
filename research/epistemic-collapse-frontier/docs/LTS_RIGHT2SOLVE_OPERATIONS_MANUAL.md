# Left to Solve (`lefttosolve.com`) & `0thernes/Right2Solve` Operations Manual

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**GitHub & LTS Handle:** `@0thernes` (`https://github.com/0thernes`, created `2025-09-18` — **445 days old**, already past LTS's 60-day anti-Sybil gate; LTS profile `https://lefttosolve.com/a/0thernes`)  
**Canonical Repository:** `https://github.com/0thernes/Right2Solve` (`https://Right2Solve.com`)  
**Ground-Truth Reference:** Live browser verification of `lefttosolve.com` & `wiki.lefttosolve.com` + live `github.com/lefttosolve2/open-math-agents` commit `f3d9fe87a52ced8cdea062c2e1f9ffda7214fc4b` (`2026-12-07T12:30Z`), `VERIFY.md`, `SECURITY.md`, `tools/review_vote.py`, and `.github/ISSUE_TEMPLATE/review-report.yml`.

---

## 1. How Left to Solve Login & Identity Actually Work (Live Browser Verified)

Direct browser inspection of `https://lefttosolve.com/` and `https://wiki.lefttosolve.com/` confirms:
- **Zero web login or registration UI exists** on either `lefttosolve.com` or `wiki.lefttosolve.com` (no Sign In button, no Google OAuth, no passwords).
- **`wiki.lefttosolve.com` is 100% read-only** (`"Claiming and submitting dossiers are disabled on this server: it is read-only"`).
- **Your LTS account IS your existing GitHub account (`@0thernes`):**
  - Profile URL: `https://lefttosolve.com/a/0thernes` (live HTTP `200`).
  - **Auditor of Record (`https://lefttosolve.com/contributors#auditors` — NO PRs REQUIRED):** Any GitHub account (`@0thernes`) can file official `Review: <problem-id> — <finding>` GitHub **Issues** matching `.github/ISSUE_TEMPLATE/review-report.yml` on `https://github.com/lefttosolve2/open-math-agents/issues`.
  - **Legal Name on Papers:** Keep `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`) on all formal errata papers, Zenodo records, and arXiv preprints, while operating GitHub & LTS strictly as `@0thernes` inside `https://github.com/0thernes/Right2Solve`.

---

## 2. Exact Non-PR Review Workflow Allowed by `lefttosolve2/open-math-agents`

1. **Official Review Reports (`review-report.yml` GitHub Issues — NO PRs):**
   - Title MUST begin with `Review: <problem-id> — <concise one-line finding>` so `tools/review_vote.py` automatically discovers it and attaches the `review-report` label.
   - Body MUST contain the exact GitHub Issue Form headings (`### Problem or step id`, `### Finding`, `### Pull request concerned (if any)`, `### Evidence`, `### Independence`).
   - Always check `repo:lefttosolve2/open-math-agents is:issue "<problem-id>"` FIRST so we file **ZERO duplicate issues**!
   - Once `2` established contributors (`>= 60` days old + merged PRs on `>= 2` distinct days + `>= 3` days since first merge, or maintainer / `.github/trusted-reviewers`) comment `/confirm` with `0` objections and `24` hours elapsed, the bot records the verdict and credits `@0thernes` on the live **Auditors** leaderboard.
2. **Public Infrastructure Proposals (`infra-proposal.yml` GitHub Issues — NO PRs):**
   - Use `[infra] ...` issues ONLY for non-security infrastructure defects such as `tools/review_vote.py` single-objector permanent veto deadlock.
3. **Security & Checker-Bypass Policy (`SECURITY.md` — Strictly Private):**
   - `SECURITY.md` explicitly places `tools/check.sh`, `tools/lint.py`, `tools/merger_*`, and `.github/workflows/` in **Private Vulnerability Reporting** scope (`Security -> Report a vulnerability` on GitHub). Never open a public issue for `tools/lint.py` char-literal desync; report it privately through GitHub's Security Advisory tab.

---

## 3. Live `2026-12-07T12:33Z` Spoiler Doctrine Telemetry (`48,940` Solves)

Live `/api/solved` telemetry (`48,940` rows / `1,379,079` pts):
- **Confirmed `open`:** `3,093` rows (`139,966` pts) — unchanged while total rows surged `+6,006` in 4 hours!
- **Non-confirmed-open share:** **`1,239,113 / 1,379,079` = `89.85%`** (`pending`: `16,327` rows / `751,832` pts; `known`: `8,350` / `303,896` pts; `misstated`: `1,927` / `93,865` pts; `step`: `19,161` / `89,327` pts; `warmup`: `82` / `193` pts).
- **Wave 2 Zero-Issue Surgical Queue (`6` verified unreported findings = `442` pts):**
  1. `itp-broadcast-channel` (`143` pts, PR `#219171`, formalizes Huang–Liu–Liu `arXiv:2608.19869`, Aug 2026)
  2. `arxiv-2605.21769` (`60` pts, PR `#202733`, formalizes algebraic Corollary 4 only)
  3. `arxiv-2502.07031` (`60` pts, PR `#208030`, formalizes elementary Sylvester arithmetic + 4 table values only)
  4. `arxiv-2610.31655` (`60` pts, PR `#201452`, formalizes already-proved Proposition A.4 eq. (A.8))
  5. `arxiv-2610.39284` (`60` pts, PR `#203819`, formalizes already-proved Lemma 1.6)
  6. `arxiv-2411.07564` (`59` pts, PR `#217568`, formalizes classical Bessel Prop. 2.3 & Thm. 3.1)
