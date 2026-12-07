<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Collegial Academic Errata Outreach Pack (`outreach/`)

This directory contains ready-to-review, strictly scholarly, commit-pinned erratum reports and upstream patch proposals for the maintainers of **Left to Solve** (`lefttosolve2/open-math-agents`, `lefttosolve.com`, `wiki.lefttosolve.com`) and linked external contributor repositories.

## Ethical Dispatch Policy
- **Zero automated unsolicited posting:** No GitHub issues or emails are sent automatically during build or verification.
- **Human sign-off required:** Review each markdown/text draft below, verify current upstream commit status, authenticate `gh auth login`, and execute `outreach/dispatch_gh_issues.ps1` (dry-run by default; pass `-Execute` only after review).
- **Constructive tone:** Every report cites exact commit SHA (`bbebac7841fa8e91f9b06d5bbee40d0da6b72319`), exact line numbers, SHA-256 digests, minimal Lean reproductions, and concrete repair patches.

## Dispatch Index
| File | Target | Scope |
| :--- | :--- | :--- |
| `ISSUE_E1_order_invariant_queries.md` | `lefttosolve2/open-math-agents` | `E1`: `Fin.instLT` shadowing at `opg-order-invariant-queries.lean:38` + constructive `tw = 0` repair |
| `ISSUE_E2_E3_polarity_collapse.md` | `lefttosolve2/open-math-agents` | `E2`, `E3`: `Prop`-carrier & unconstrained universal relation collapse (`wpc-hilbert-twelfth-problem`, `wpc-final-state-conjecture`) |
| `ISSUE_E4_E5_E6_statement_repairs.md` | `lefttosolve2/open-math-agents` | `E4` (`n ≥ 2` Manin), `E5` (`T1`/`T2` Bost), `E6` (`(j + 1) % n` Holyhedron) |
| `ISSUE_E7_E8_lint_and_placeholders.md` | `lefttosolve2/open-math-agents` | `E7` (24 inline MP reductions on 5/7 Clay Millennium Problems + `tools/lint.py` patch) & `E8` (229 placeholders, Komlós, `/papers` 404) |
| `ISSUE_E9_KoaOkano_oeis_errata.md` | `KoaOkano/Theorems-My-Chat-PRoved` | `E9`: Erratum notice for 8 LTS-flagged OEIS entries published externally |
| `EMAIL_Guillaume_Baud_LTS_Maintainers.txt` | Left to Solve Maintainers | Executive summary & offer of upstream PR for `tools/lint.py` |
| `dispatch_gh_issues.ps1` | GitHub CLI (`gh`) | Dry-run-by-default dispatch wrapper (`-Execute` to submit) |
