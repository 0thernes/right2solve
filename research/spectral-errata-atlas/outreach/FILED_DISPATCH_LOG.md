<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Live Upstream Dispatch Receipt (`lefttosolve2/open-math-agents`)

- **Reporter / Author:** Alexander Stephen Donahue (`0thernes`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
- **Dispatch Date:** 2026-12-07
- **Live Upstream Commit Verified:** `8e9ac947215e00226b15e94580f11cb70a5342a5` (`lefttosolve2/open-math-agents`)
- **Submission Policy:** Zero pull requests; strictly constructive public GitHub Issues (`review-report.yml` & checker bug report) plus GitHub Private Vulnerability Reporting per upstream `SECURITY.md`. Every item was verified live on `8e9ac947` and checked for zero duplicates prior to filing.

## 1. Public GitHub Issues Filed as `0thernes`

| # | Target | Channel / Label | Issue # | Live URL | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `mo-107437` | `review-report` | `#221481` | https://github.com/lefttosolve2/open-math-agents/issues/221481 | Golf overwrite replaced certified $C_4$ refutation with degenerate $n=1, A=0$ zero matrix; links live Lean 4.35.0 `Link1_ZhangBlockMatrix.lean`. |
| 2 | `mo-217457` | `review-report` | `#221488` | https://github.com/lefttosolve2/open-math-agents/issues/221488 | Golf overwrite replaced ~1,000-line proof with degenerate $X_2 \equiv X_3 \equiv 0$; links live `Link5_InsuranceDeterminants.lean`. |
| 3 | `mo-298064` | `review-report` | `#221493` | https://github.com/lefttosolve2/open-math-agents/issues/221493 | Degenerate $1\times 1$ witness ($m=t=1, \mathbb{F}_2$) left `confirmed`; links live `Link3_SymMatrixTraceBias.lean`. |
| 4 | `mo-331165` | `review-report` | `#221500` | https://github.com/lefttosolve2/open-math-agents/issues/221500 | Degenerate constant density ($\rho \equiv 1, \nabla\rho \equiv 0$) left `confirmed`; links live `Link4_SolenoidalCurrents.lean`. |
| 5 | `mo-237999` | `review-report` | `#221515` | https://github.com/lefttosolve2/open-math-agents/issues/221515 | Statement omits Question (b) ($\dim\ker A = 1$) and proof uses reducible zero-row sink; links live `Link2_DirectedLaplacian.lean`. |
| 6 | `oeis-a357127` | `review-report` | `#221527` | https://github.com/lefttosolve2/open-math-agents/issues/221527 | Golf overwrite replaced certified non-degenerate `(35, 61)` witness explicitly avoiding $a=1$ with the exact degenerate $a=1$ case `(16, 18)`. |
| 7 | `opg-alexas-conjecture-on-primality` | `review-report` | `#221554` | https://github.com/lefttosolve2/open-math-agents/issues/221554 | Unique `confirmed` entry (`3,098/3,099`) missing `proofs/opg-alexas-conjecture-on-primality.lean` on `main` (HTTP 404). |
| 8 | `tools/prooflen.py` | Checker bug report | `#221563` | https://github.com/lefttosolve2/open-math-agents/issues/221563 | Omits delimited identifiers and char literals (unbounded length spoofing) + fails to invalidate `open_review.json` on golf overwrites; includes minimal defensive unified diff and `Link6_LexerSoundness.lean`. |

*(Prior `0thernes` issue `#194711` on `arxiv-2610.17046` was already open on Dec 5, 2026.)*

## 2. Strictly Private Security Disclosure (`SECURITY.md`)

| Advisory ID | Visibility | Severity / State | URL | Scope |
| :--- | :--- | :--- | :--- | :--- |
| `GHSA-h4hf-x29g-75pw` | Private (`lefttosolve2` maintainers + `0thernes` only) | `High` / `Triage` | https://github.com/lefttosolve2/open-math-agents/security/advisories/GHSA-h4hf-x29g-75pw | Pre-compile `tools/lint.py` hardening (`strip_comments` character-literal mode + line 600 safe AST evaluation; `0` wild exploits on `main`; defensive patches provided privately). |

## 3. Left to Solve Account (`0thernes`) Verification
- **Profile URL:** `https://lefttosolve.com/a/0thernes` (HTTP 200, bound directly to `https://github.com/0thernes`; Left to Solve has no separate on-site registration or web forms — review reports route exclusively to GitHub Issues and security disclosures to GitHub Security Advisories).
- **Optional Direct Signed API (`/api/submit`):** `https://github.com/0thernes.keys` currently lists `0` SSH keys; if direct signed site API submissions are ever desired in the future, adding a standard Ed25519 SSH public key in GitHub Settings (`Settings -> SSH and GPG keys`) enables it automatically within 10 minutes per upstream `docs/site-submissions.md`.
