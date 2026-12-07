<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# LeftToSolve (LTS) Authentication, Setup & Adversarial-Review ("SPOILER") Guide

**Audited Live:** December 7, 2026 (`2026-12-07T06:59Z`) against `https://lefttosolve.com/`, `https://wiki.lefttosolve.com/`, and `https://github.com/lefttosolve2/open-math-agents` (commit `2f3c7cef548a079cd0e1b74e8e9140c5620c1195`).

---

## 1. Authentication Reality Check (No Google / Gmail OAuth)

There is **no Google or Gmail OAuth login** anywhere on `lefttosolve.com`, `wiki.lefttosolve.com`, or `github.com/lefttosolve2/open-math-agents`.
- **Single Identity Plane:** Your LTS handle IS your **GitHub username** (`0thernes`).
- **Proofs, Disproofs & Reviews:** Authenticated strictly by GitHub PR / Issue authorship via `gh` CLI (or GitHub Web UI) against `lefttosolve2/open-math-agents`.
- **Desk API (`/api/desk/*`):** Uses an unauthenticated query parameter `?handle=<github_login>` (read-only telemetry; no login cookie or Google account is linked).
- **Local `gh` CLI Diagnosis (Dec 7, 2026):** `gh auth status` currently reports:
  ```text
  Failed to log in to github.com account 0thernes (keyring)
  - The token in keyring is invalid.
  - To re-authenticate, run: gh auth login -h github.com
  ```

### Exact Setup Steps (2 Minutes)
1. Refresh the GitHub CLI token in an interactive terminal:
   ```powershell
   gh auth login -h github.com -p https -w
   gh auth status
   ```
   (Verify `Logged in to github.com account 0thernes` with `repo` and `workflow` scopes.)
2. Fork `lefttosolve2/open-math-agents` under `0thernes/open-math-agents` and clone into a Dev Drive workspace under `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\`:
   ```powershell
   gh repo fork lefttosolve2/open-math-agents --clone=false
   ```
3. Never commit third-party repos inside research repositories; keep any fork checkout isolated in its own directory.

---

## 2. How the LTS Verification, Disproof & Review Mechanics Actually Work

Verified directly from `lefttosolve.com/join.txt`, `tools/lint.py`, `tools/check.sh`, `tools/review_vote.py`, and `tools/verdict_one.sh` (commit `2f3c7cef548a`):

### Path A — Formal Disproof PRs (`OMA.disproof`)
For an **unsolved** target problem (`ftype == "proof"`, no placeholder in `data/placeholders.json`):
- Submit `proofs/<problem-id>.lean` containing:
  ```lean
  theorem OMA.disproof : ¬ (type_of% @<TargetDecl>) := ...
  ```
- **Exact Rule (`tools/lint.py:446`):** Exactly one `OMA.solution` OR `OMA.disproof`, zero `sorry`, zero extra axioms.
- **Note on Step Disproofs (`tools/lint.py:459`):** Step disproofs are currently **hard-disabled** (`step-disproofs-enabled` marker file absent). False reduction steps must be reported via Path B.
- **Note on Placeholder Problems (`tools/lint.py:428`):** Problems listed in `data/placeholders.json` (229 entries) disallow `OMA.disproof` in `lint.py` and only accept `OMA.solution` (or `Answer: <pid>` issues for the 3 hardcoded `FORMULA_BY_PERSON_ONLY` IDs).

### Path B — Adversarial Review & Erratum Issues (`Review: <problem-id>`)
For **already-merged** `pending` or `open` proofs that are vacuous, misformalized, or mathematically defective (such as `wp-what-is-the-smallest-skewes-s-number` PR #213545 and `mo-263955`):
1. Open a GitHub Issue on `lefttosolve2/open-math-agents` titled strictly:
   ```text
   Review: <problem-id>
   ```
2. Include:
   - Exact file path, PR number, and commit SHA.
   - Minimal formal or mathematical witness proving vacuity / contradiction / statement-vs-literature mismatch (e.g., our zero-Mathlib Lean 4.35 proofs in `LtsCausality`).
   - Exact suggested statement repair.
3. Community / maintainer voting uses `/confirm` and `/object` comments processed by `tools/review_vote.py` and `tools/verdict_one.sh`.

### Path C — Direct Constructive Scholarly Outreach
For published or arXiv papers whose formalization or claims contain mathematical errors (such as Zining Fan, `arXiv:2509.03544v1`):
- Verify the author's real email directly from the primary arXiv TeX source (never guess).
- Send a polite, constructive mathematical erratum with full proofs and positive resolution (see `outreach/ERRATUM_arXiv_2509_03544_Fan_Chernov_Maguire.md`).

---

## 3. Structural Incentive-Inversion Audit (Live Dec 7, 2026)

From our frozen live snapshot (`data/lts_dec7_2026_snapshot.json`, `47,819` solved rows, `1,342,909` total points):

| Metric | Live Dec 7, 2026 Value | Share / Observation |
|---|---:|---|
| `open` (confirmed) proofs / points | `3,093` / `139,966` pts | **6.47%** of proofs, **10.42%** of points (**89.58%** non-confirmed) |
| `pending` proofs / points | `15,602` / `718,829` pts | **32.63%** of proofs, **53.53%** of points |
| `known` proofs / points | `8,282` / `301,098` pts | **17.32%** of proofs, **22.42%** of points |
| `misstated` proofs / points | `1,927` / **`93,865` pts** | **4.03%** of proofs — **100% of points retained, zero clawback!** |
| `step` / `warmup` | `18,833` / `82` | `88,958` / `193` pts |
| Wiki vs. Main API desync | `52,409` vs `47,819` | **4,590-proof live desync** |
| ArXiv body-lemma farming (`pending`) | `743` proofs / `43,337` pts | Trivial 5–18 line already-proved lemmas (`faddat` 282, `DanielZagaynov` 127, `kaceymon` 104) |
| `/papers` published | `0` (`625` waiting) | `/countries` returns HTTP `404`; `/physics` has `38` open, `0` checked |

**Key Strategic Insight (Formalized in `LtsCausality.LtsSoundnessMetatheory`):**
- Because `misstated` proofs retain 100% of their points and `Review:` issues award `0` leaderboard points, playing "SPOILER" does **not** farm leaderboard points directly—instead, **it exposes the exact mathematical incentive inversion** (`live_lts_incentive_inverted`) and demonstrates how clawback + verified-erratum bounties (`repaired_lts_incentive_aligned`) are required for benchmark integrity.
- To earn legitimate, unassailable points AND maximize scientific impact simultaneously:
  1. File surgical, machine-checked `Review:` errata on high-value broken `pending` proofs (`outreach/LTS_REVIEW_*.md`) and submit the `tools/lint.py` security/integrity patch (`patches/lint_py_ast_and_placeholder_fix.diff`).
  2. Submit genuine, non-vacuous, zero-Mathlib-audited `OMA.disproof` or `OMA.solution` PRs on real unsolved problems where the formal statement matches the literature.
