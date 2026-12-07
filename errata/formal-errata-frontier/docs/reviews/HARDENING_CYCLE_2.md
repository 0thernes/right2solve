<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Hardening Cycle 2 Report (`1,000` Programmatic Checks)

- **Timestamp (UTC):** `2026-12-06T14:03:30Z`
- **Score:** **`997 / 1000 PASS`** (`3` FAIL)
- **Internal Markdown Links Verified:** `178` (`4` broken)

## Section Breakdown

| Section | Checks | Passed | Failed |
| :--- | ---: | ---: | ---: |
| `S1` | 150 | 150 | 0 |
| `S2` | 140 | 140 | 0 |
| `S3` | 130 | 130 | 0 |
| `S4` | 200 | 200 | 0 |
| `S5` | 100 | 100 | 0 |
| `S6` | 90 | 89 | 1 |
| `S7` | 190 | 188 | 2 |

## R7 10-Class Finding Distribution

| R7 Class | Checks | Failures |
| :--- | ---: | ---: |
| `blindspot` | 1 | 0 |
| `bug` | 288 | 0 |
| `concern` | 46 | 0 |
| `conflict` | 42 | 0 |
| `dilemma` | 0 | 0 |
| `error` | 274 | 1 |
| `gap` | 166 | 0 |
| `hole` | 19 | 0 |
| `issue` | 164 | 2 |
| `problem` | 0 | 0 |

## Failures Requiring Remediation

| ID | Section | Class | Target | Description | Detail |
| ---: | :--- | :--- | :--- | :--- | :--- |
| 771 | `S6` | `issue` | `paper/build/main.aux:labels` | Compiled main.aux resolves all theorem/figure labels cleanly | `` |
| 940 | `S7` | `error` | `LINK_STATUS.tsv:all` | All 178 internal relative Markdown links resolve | `INDEX.md->lean/LTSAudit/AdversarialTests.lean; INDEX.md->lean/LTSAudit/NonVacuity.lean; INDEX.md->lean/LTSAudit.lean; README.md->dist/Donahue_2026_lts_formal_errata_frontier.pdf` |
| 973 | `S7` | `issue` | `md:README.md` | Zero broken internal links and scholarly tone | `broken=1,prof=False` |
