<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Constructive Public Errata & Maintainer Outreach Index (`lefttosolve2/open-math-agents`)

**Live Verified Upstream Target:** `https://github.com/lefttosolve2/open-math-agents` at commit `8e9ac947215e00226b15e94580f11cb70a5342a5` (2026-12-07; full-corpus 110,151-file snapshot pinned at `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06), `https://lefttosolve.com`, and `https://wiki.lefttosolve.com`.

All reports below are formatted to match upstream `.github/ISSUE_TEMPLATE/review-report.yml` and `VERIFY.md`, authored by Alexander Stephen Donahue (`0thernes`), and backed by zero-Mathlib Lean 4.35.0 proofs (`lean/LtsSpectralAtlas/`) verified across 6 independent Lean kernels and 9 polyglot engines.

> **Coordinated Disclosure Policy:** Pre-compile security hardening findings for `tools/lint.py` (character-literal lexer desync and line 600 `eval()` exponentiation DoS) are **strictly excluded** from public issues and this repository and reported privately via GitHub Private Vulnerability Reporting per upstream `SECURITY.md`. Zero wild exploits exist across all `71,343` merged proof and reduction files on `main`.

## Public Review Reports (8 Non-Duplicate Verified Findings on Live `8e9ac947`)

| # | Report File | Target Problem / Checker | Category | Summary |
| :--- | :--- | :--- | :--- | :--- |
| 1 | [01_mo_107437_review_report.md](errata_reports/01_mo_107437_review_report.md) | `mo-107437` (PR #35021) | Golf overwrite to degenerate `n=1, A=0` | Replaced certified `C_4` refutation with edgeless `n=1`; provides full `C_4` + `C_5` + exact Hurwitz curve Lean proof. |
| 2 | [02_mo_217457_review_report.md](errata_reports/02_mo_217457_review_report.md) | `mo-217457` (PR #28432) | Golf overwrite to degenerate `X_2=X_3=0` | Replaced ~1,000-line proof with 12-line zero-claim witness; provides strictly non-degenerate 3-atom dual refutation. |
| 3 | [03_mo_298064_review_report.md](errata_reports/03_mo_298064_review_report.md) | `mo-298064` (PR #24510) | Degenerate `1x1` witness (`m=t=1, F_2`) | Replaces `1x1` witness with exact shear-orbit bijection + odd-`q` bias law `G_{q,m}(X)`. |
| 4 | [04_mo_331165_review_report.md](errata_reports/04_mo_331165_review_report.md) | `mo-331165` (PR #24394) | Degenerate constant `rho=1` witness | Replaces constant `rho=1` witness with exact 1-jet PDE equivalence & infinite smooth orthogonal family. |
| 5 | [05_mo_237999_review_report.md](errata_reports/05_mo_237999_review_report.md) | `mo-237999` (PR #33532) | Omitted Question (b) + zero-row sink | Restores omitted `dim ker A = 1` question and proves complete PSD <=> Eulerian + strong connectivity + `5x5` no-zero-row witness. |
| 6 | [08_oeis_a357127_review_report.md](errata_reports/08_oeis_a357127_review_report.md) | `oeis-a357127` (PR #24312) | Golf overwrite to degenerate `a=1` (`16, 18`) | Replaced certified `(35, 61)` witness explicitly avoiding `a=1` with the exact degenerate `a(16)=a(18)=1` case. |
| 7 | [06_opg_alexas_missing_proof.md](errata_reports/06_opg_alexas_missing_proof.md) | `opg-alexas-conjecture-on-primality` | Missing confirmed proof file (HTTP 404) | Unique confirmed entry (`3,098/3,099`) missing `proofs/opg-alexas-conjecture-on-primality.lean` on `main`. |
| 8 | [07_checker_prooflen_and_lint_dos.md](errata_reports/07_checker_prooflen_and_lint_dos.md) | `tools/prooflen.py` | Unbounded length spoofing & review drift | Omits delimited identifiers and char literals; does not invalidate `open_review.json` on overwrites. Includes defensive unified diff. |
