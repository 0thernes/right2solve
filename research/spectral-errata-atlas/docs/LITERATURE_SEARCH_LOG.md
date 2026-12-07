<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Live Literature & Citation Verification Log (`docs/LITERATURE_SEARCH_LOG.md`)

Executed via `python scripts/verify_citations.py` on December 6, 2026 (`results/citations_verification_receipt.json`). Every bibliographic DOI was queried live against `https://api.crossref.org/works/<doi>` (with zero retraction flags) and every MathOverflow question was queried live against `https://api.stackexchange.com/2.3/questions/<id>?site=mathoverflow`.

## 1. Crossref Live-Verified Scholarly Citations (`7/7 PASS`, `0` Retractions)

| BibTeX Key | Author(s) & Year | Verified DOI | Live Crossref Verification Result |
| :--- | :--- | :--- | :--- |
| `hurwitz1895` | A. Hurwitz (1895) | `10.1007/BF01446812` | HTTP 200 — *Mathematische Annalen* 46(2):273–284, 0 retractions |
| `carlitz1954` | L. Carlitz (1954) | `10.1215/S0012-7094-54-02114-6` | HTTP 200 — *Duke Mathematical Journal* 21(1):123–137, 0 retractions |
| `macwilliams1969` | J. MacWilliams (1969) | `10.1080/00029890.1969.12000160` | HTTP 200 — *American Mathematical Monthly* 76(2):152–164, 0 retractions *(caught & fixed draft typo `...161` -> `...160`!)* |
| `fiedler1973` | M. Fiedler (1973) | `10.21136/CMJ.1973.101168` | HTTP 200 — *Czechoslovak Mathematical Journal* 23(2):298–305, 0 retractions |
| `chung2005` | F. Chung (2005) | `10.1007/s00026-005-0237-z` | HTTP 200 — *Annals of Combinatorics* 9(1):1–19, 0 retractions |
| `horn_johnson2012` | R. A. Horn & C. R. Johnson (2012) | `10.1017/CBO9781139020411` | HTTP 200 — *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 0 retractions |
| `demoura2021` | L. de Moura & S. Ullrich (2021) | `10.1007/978-3-030-79876-5_37` | HTTP 200 — *CADE 28*, LNCS 12699:625–635, Springer, 0 retractions |

## 2. MathOverflow StackExchange API Live-Verified Sources (`5/5 PASS`)

| BibTeX Key | Question ID | Verified Author Handle | Creation Year | Live API Result |
| :--- | :--- | :--- | :--- | :--- |
| `mo107437` | `107437` | Zhang Changhe | 2012 | HTTP 200 — verified title & URL |
| `mo217457` | `217457` | Fancier of Mathematica | 2015 | HTTP 200 — verified title & URL |
| `mo237999` | `237999` | Skrodde | 2016 | HTTP 200 — verified title & URL |
| `mo298064` | `298064` | Singh | 2018 | HTTP 200 — verified title & URL |
| `mo331165` | `331165` | Raphael J. F. Berger | 2019 | HTTP 200 — verified title & URL |

## 3. Corrections Caught by Live Verification
- Caught a draft DOI digit typo for `macwilliams1969` (`10.1080/00029890.1969.12000161` returned HTTP 404) and corrected it to verified `10.1080/00029890.1969.12000160` prior to compiling `paper/main.tex`.
- Dropped an unverified secondary Buckhiester (1972) DOI candidate in favor of live-verified `fiedler1973` (`10.21136/CMJ.1973.101168`).
