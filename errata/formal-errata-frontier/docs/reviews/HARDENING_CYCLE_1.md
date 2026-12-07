<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Hardening Cycle 1 Report (`1,000` Programmatic Checks)

- **Timestamp (UTC):** `2026-12-06T14:00:05Z`
- **Score:** **`977 / 1000 PASS`** (`23` FAIL)
- **Internal Markdown Links Verified:** `175` (`1` broken)

## Section Breakdown

| Section | Checks | Passed | Failed |
| :--- | ---: | ---: | ---: |
| `S1` | 150 | 145 | 5 |
| `S2` | 140 | 140 | 0 |
| `S3` | 130 | 125 | 5 |
| `S4` | 200 | 200 | 0 |
| `S5` | 100 | 99 | 1 |
| `S6` | 90 | 82 | 8 |
| `S7` | 190 | 186 | 4 |

## R7 10-Class Finding Distribution

| R7 Class | Checks | Failures |
| :--- | ---: | ---: |
| `blindspot` | 2 | 1 |
| `bug` | 290 | 2 |
| `concern` | 45 | 0 |
| `conflict` | 46 | 10 |
| `dilemma` | 0 | 0 |
| `error` | 271 | 1 |
| `gap` | 165 | 2 |
| `hole` | 19 | 4 |
| `issue` | 162 | 3 |
| `problem` | 0 | 0 |

## Failures Requiring Remediation

| ID | Section | Class | Target | Description | Detail |
| ---: | :--- | :--- | :--- | :--- | :--- |
| 37 | `S1` | `conflict` | `docs/reviews/red-team-audit.md` | UTF-8, zero NUL, zero LLC, zero template/local-path/stale-sibling tokens | `utf8=True,nul=False,llc=False,ph=False,local_path=False,stale=True` |
| 38 | `S1` | `blindspot` | `docs/reviews/TEN_PASS_REVIEW.md` | UTF-8, zero NUL, zero LLC, zero template/local-path/stale-sibling tokens | `utf8=True,nul=False,llc=True,ph=False,local_path=False,stale=False` |
| 54 | `S1` | `conflict` | `lean/LTSAudit/AdversarialTests.lean` | UTF-8, zero NUL, zero LLC, zero template/local-path/stale-sibling tokens | `utf8=True,nul=False,llc=False,ph=False,local_path=False,stale=True` |
| 55 | `S1` | `conflict` | `lean/LTSAudit/NonVacuity.lean` | UTF-8, zero NUL, zero LLC, zero template/local-path/stale-sibling tokens | `utf8=True,nul=False,llc=False,ph=False,local_path=False,stale=True` |
| 56 | `S1` | `conflict` | `lean/LTSAudit.lean` | UTF-8, zero NUL, zero LLC, zero template/local-path/stale-sibling tokens | `utf8=True,nul=False,llc=False,ph=False,local_path=False,stale=True` |
| 409 | `S3` | `hole` | `lint:E1_stmt.lean` | Lint patch triggers E1-TYPECLASS-SHADOWING | `['E1-LETI-SHADOW']` |
| 410 | `S3` | `hole` | `lint:E2_stmt.lean` | Lint patch triggers E2-PROP-CARRIER-STRUCT | `['E2-PROP-FIELD-IN-STRUCTURE', 'E2-PROP-FIELD-IN-STRUCTURE']` |
| 411 | `S3` | `hole` | `lint:E3_stmt.lean` | Lint patch triggers E3-UNCONSTRAINED-PROP-MODEL | `['E3-UNCONSTRAINED-UNIVERSAL-REL']` |
| 416 | `S3` | `hole` | `lint:E8_alexa_stmt.lean` | Lint patch triggers E8-UNGUARDED-PLACEHOLDER | `[]` |
| 419 | `S3` | `bug` | `lint:string_literal_trap` | Zero false positives on lexical trap | `[LintDiagnostic(rule_id='E6-MOD-PRECEDENCE', severity='HIGH', message='Unparenthesized `... + 1 % n` parses as `... + (1 % n)` in Lean 4; use `(... + 1) % n`.')]` |
| 635 | `S5` | `bug` | `moonlab:sha256` | Moonlab WASM binary pinned SHA-256 matches vendor file | `` |
| 748 | `S6` | `conflict` | `tex:value:12,158,603,016` | Monograph matches frozen receipt for Manin M=100,000 p1Count | `` |
| 749 | `S6` | `conflict` | `tex:value:6,079,301,507` | Monograph matches frozen receipt for Manin M=100,000 coprimeGrid | `` |
| 750 | `S6` | `conflict` | `tex:value:0.60792812` | Monograph matches frozen receipt for QRNG mean coprime density | `` |
| 751 | `S6` | `conflict` | `tex:value:0.60713125` | Monograph matches frozen receipt for PRNG mean coprime density | `` |
| 752 | `S6` | `conflict` | `tex:value:0.761524` | Monograph matches frozen receipt for Holm-Bonferroni p-value | `` |
| 753 | `S6` | `conflict` | `tex:value:17,020,966` | Monograph matches frozen receipt for leanexport byte size | `` |
| 770 | `S6` | `issue` | `paper/build/main.log:overfull` | Zero Overfull \hbox warnings in TeX log | `` |
| 771 | `S6` | `issue` | `paper/build/main.log:undef` | Zero undefined references or citations in TeX log | `` |
| 939 | `S7` | `error` | `LINK_STATUS.tsv:all` | All 175 internal relative Markdown links resolve | `README.md->dist/Donahue_2026_lts_formal_errata_frontier.pdf` |
| 972 | `S7` | `issue` | `md:README.md` | Zero broken internal links and scholarly tone | `broken=1,prof=False` |
| 988 | `S7` | `gap` | `LIMITATIONS.md:epistemic` | LIMITATIONS.md states 0/1,900 open conjectures and not peer reviewed | `` |
| 998 | `S7` | `gap` | `LIMITATIONS.md:epistemic#19` | LIMITATIONS.md states 0/1,900 open conjectures and not peer reviewed | `` |
