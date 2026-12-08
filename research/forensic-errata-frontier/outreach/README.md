# Outreach & Responsible Disclosure Dossiers (`outreach/`)

Every dossier in this directory is written in an objective, courteous, peer-review scholarly
register formatted directly to the live Left to Solve non-PR review workflow
(`.github/ISSUE_TEMPLATE/review-report.yml` on `lefttosolve2/open-math-agents`). **Zero Pull
Requests** are opened against upstream.

## Responsible Disclosure & Sanctioned Submission Protocol

1. **Private-first security disclosure (`01_lts_maintainer_verifier_security_patch.md`):**
   Vulnerability **V1** (`tools/lint.py` L429–440 helper-indirection bypass affecting `226/229`
   `data/placeholders.json` targets) and **V3** (`'"'` char-literal lexer desync) are live on
   upstream commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0`. Share the patch
   (`patches/lts_verifier_hardening.patch`) privately with the `lefttosolve2/open-math-agents`
   maintainer (Guillaume Baud) via GitHub Private Vulnerability Reporting or email **before**
   opening any public issue containing reproduction steps.
2. **Non-security mathematical review reports (`02`–`10`):**
   Formatted strictly to `.github/ISSUE_TEMPLATE/review-report.yml` (`--label review-report`,
   `Review: <problem id> — <one-line finding>`). Submit via `outreach/submit_issues.ps1 -Execute`
   after authenticating your GitHub CLI (`gh auth login -h github.com`). The script defaults to
   `-DryRun` so nothing is posted without explicit human confirmation.
3. **Zero unsolicited automated sends:**
   Gmail draft (`r2687269334715506020`) is staged in `0_0@0thernes.art` for Alexander Stephen
   Donahue to review and send manually; no emails or GitHub issues are transmitted autonomously
   without explicit authorization.

## Dossier Index (v2.1.0 — 15 Dossiers Covering `E01`–`E19`)

| File | Target Audience / LTS PRs | Errata Covered | Primary Evidence |
|---|---|---|---|
| `01_lts_maintainer_verifier_security_patch.md` | Guillaume Baud (Private Security Disclosure) | E11 (V1–V6), E12 | `patches/lts_verifier_hardening.patch`, `data/verifier_poc_results.json` |
| `02_erratum_prooflen_overwrites_mo107437_mo217457_mo463783.md` | `review-report` (`#35021`, `#28432`, `#33235`) | E01, E02, E08 | `DigraphSpectralDichotomy.lean`, `NonDegenerateInsuranceAndVerifier.lean` |
| `03_erratum_mo298064_finite_field_universal.md` | `review-report` (`#24510`) & MO 298064 | E03 | `FiniteFieldTraceRank.lean` |
| `04_erratum_mo331165_solenoidal_pde_decaying.md` | `review-report` (`#24394`) & MO 331165 | E04 | `SolenoidalCurrentPDE.lean` |
| `05_erratum_wiki_euler_mersenne_mod3_ring_and_euler1747.md` | `review-report` (`#79662`..`#81424`, `#124820`) & `@loopstudioapp` | E05, E06 | `Mod3QuadraticVacuityRing.lean` |
| `06_erratum_mo137989_apery_franel4_obstruction.md` | `review-report` (`#37848`) & MO 137989 (Zhi-Wei Sun) | E09 | `TrinomialAperySupercongruence.lean`, `data/rust_oracle_w4_5000.json` |
| `07_erratum_arxiv_2603_18243_fixed_cutoff_drift.md` | `review-report` (`GuillaumeBAUD-coder#8540`) & Hyman | E10 | `NonDegenerateInsuranceAndVerifier.lean` |
| `08_audit_already_answered_mo_mse_confirmed.md` | `review-report` (`#26551`, `#35403`) & Review Team | E07 | `data/forensic_evidence_2026_12_06.json` |
| `09_review_report_oeis_a357127_bouras.md` | `review-report` (`#24312`, `@agchua`) & OEIS A357127 | E13 | `BourasA357127Resolution.lean`, `data/live_census_2026_12_07.json` |
| `10_review_report_2026_12_07_live_census_and_prior_work.md` | `review-report` (`#164101`, `@LocalSymmetry`) & Ledger Team | E14 | `LiveCensus20261207.lean`, `data/live_census_2026_12_07.json` |
| `11_review_report_oeis_a298076_ordowski.md` | `review-report` (`#30495`, `@rexmhall09`) & OEIS A298076 | E15 (F12) | `OrdowskiA298076Resolution.lean`, `lts-compat/proofs/oeis-a298076.lean` |
| `12_review_report_wpc_hilbert_twelfth_problem.md` | `review-report` (`#171287`, `@AndrewG179`, 162 pts) | E16 (F13) | `GrandConjectureVacuityCollapses.lean` |
| `13_review_report_wpc_final_state_conjecture.md` | `review-report` (`#204181`, `@faddat`, 144 pts) | E17 (F14) | `GrandConjectureVacuityCollapses.lean` |
| `14_review_report_wp_first_order_theories.md` | `review-report` (`#222826`, `@wqty123`, 96 pts) | E18 (F15) | `GrandConjectureVacuityCollapses.lean` |
| `15_review_report_wp_differential_poincare_dim0.md` | `review-report` (`#222823`, `@wqty123`, 96 pts) | E19 (F16) | `GrandConjectureVacuityCollapses.lean` |
