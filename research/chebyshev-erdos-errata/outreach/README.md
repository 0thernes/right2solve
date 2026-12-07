# Non-PR Outreach, Review Reports & Direct Website Submission Toolkit (`0thernes`)

This directory contains **zero-PR**, commit-pinned errata reports, official Left to Solve `review-report.yml` issue payloads, drop-in upstream verifier patches, and a direct Ed25519-signed `POST https://lefttosolve.com/api/submit` client for GitHub/LTS handle **`0thernes`** (legal author: **Alexander Stephen Donahue**, Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`; `0_0@0thernes.art`).

## 1. Direct Non-PR GitHub Issues & Review Reports (`review-reports/`)

All 12 structured reports in [`review-reports/`](review-reports/) match upstream's official `.github/ISSUE_TEMPLATE/review-report.yml` fields and commit-pinned verbatim Lean source lines (`bbb6516520f25cab040f7d79443838f3ec29202c` & `c9fb3b6d83a450096f4325113516a49ad83bf59a`):

- **False Reduction Steps (3):** `01_Erdos142_R8_H2.md`, `02_Erdos142_R20_H2.md`, `03_Erdos142_R21_H2.md`
- **Degenerate Loopholes in `confirmed` MathOverflow Disproofs (5):** `04_mo_107437_confirmed_loophole.md`, `05_mo_237999_confirmed_loophole.md`, `06_mo_298064_confirmed_loophole.md`, `07_mo_331165_confirmed_loophole.md`, `08_mo_217457_confirmed_loophole.md`
- **Verifier & Checker Patches + Site/Ledger Integrity (2):** `09_verifier_lint_and_check_patches.md` (with tested unified diffs in `patches/`), `10_frontier_and_ledger_integrity.md`
- **External Repo Scope Clarification & Constructive Advances (2):** `11_eval_stack_edens_conjecture_variant3.md` (`Eval-stack/edens-conjecture`), `12_agoh_giuga_and_mse2615963_advances.md`

### Submit Without Any Pull Requests
- **Browser 1-Click Links:** Open [`ONE_CLICK_ISSUES.md`](ONE_CLICK_ISSUES.md) and click any pre-filled GitHub Issue link directly.
- **Automated Batch CLI (`gh`):**
  ```bash
  gh auth login -h github.com
  python outreach/submit_gh_issues.py --execute
  ```

## 2. Direct Zero-PR Website Submissions (`POST https://lefttosolve.com/api/submit`)

Left to Solve profiles resolve directly from GitHub handles — `https://lefttosolve.com/a/0thernes` already returns HTTP `200`. Direct zero-PR website submissions and country declarations authenticate via an Ed25519 SSH signing key listed on `https://github.com/0thernes.keys`:

1. Add the local public key (`~/.ssh/id_ed25519_lts.pub`) as a **Signing Key** (or Authentication Key) at `https://github.com/settings/ssh/new`.
2. Verify live readiness (waits at most 10 minutes for LTS to cache `github.com/0thernes.keys`):
   ```bash
   python outreach/lts_direct_submit.py --check-account
   ```
3. Register country `US` or submit Lean files directly to `POST https://lefttosolve.com/api/submit` with **zero GitHub PRs**:
   ```bash
   python outreach/lts_direct_submit.py --set-country US --execute
   python outreach/lts_direct_submit.py --submit proofs/<problem>.lean=./path/to/file.lean --execute
   ```

## 3. Tested Unified-Diff Patches (`patches/`)

- [`patches/tools_lint_py.patch`](patches/tools_lint_py.patch) — closes the `tools/lint.py:630` modifier regex bypass (1,320 reductions), blocks trivial 1–2 line modus-ponens splits (758 reductions), and enables step disproofs.
- [`patches/tools_check_sh.patch`](patches/tools_check_sh.patch) — enforces `-DautoImplicit=false -DrelaxedAutoImplicit=false` uniformly across all Lean verification modes.

## 4. Long-Form Technical Reports (CC-BY-4.0)

- `01_lts_review_erdos142_R8_R20_R21.md`
- `02_lts_verifier_bypasses_and_patches.md`
- `03_lts_frontier_and_ledger_audit.md`
- `04_lts_agoh_giuga_and_mse2615963_advances.md`
- `05_eval_stack_edens_conjecture_variant3_erratum.md`
