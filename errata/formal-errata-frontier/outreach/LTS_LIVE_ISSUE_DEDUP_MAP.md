<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Live Left to Solve Identity & GitHub Issue Deduplication Map (2026-12-07 UTC)

## 1. `@0thernes` Identity on Left to Solve

Left to Solve (`https://lefttosolve.com`) has **no separate website signup or user-account database**. Every contributor identity is mapped directly from their GitHub account to `https://lefttosolve.com/a/<github-handle>`:

- **Live profile URL:** `https://lefttosolve.com/a/0thernes` (verified HTTP `200 OK` on `2026-12-07`, displaying `@0thernes`'s GitHub avatar).
- **Official Auditor/Reviewer Workflow (`VERIFY.md`, Section 3 & `tools/review_vote.py`):**
  - Open an issue on `lefttosolve2/open-math-agents` using the **`review-report.yml`** form (`https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml`) with title `Review: <problem id> — <one-line finding>` and exact `### Problem or step id`, `### Finding`, `### Pull request concerned (if any)`, `### Evidence`, and `### Independence` sections.
  - For checker/linter defects, `VERIFY.md` Section 2 specifies opening an issue titled `Checker: <id>` with reproducible evidence.
  - Confirmed reviews automatically credit `@0thernes` on `https://lefttosolve.com/contributors#auditors` and `https://lefttosolve.com/a/0thernes`.
- **Existing open issue by `@0thernes`:** `#194711` (`Review: arxiv-2610.17046 — Prior Lean 4.35.0 proof & Zenodo DOI (Nov 20–28, 2026) predating PR #164101`).

## 2. Live Issue Deduplication Matrix (`lefttosolve2/open-math-agents`, Verified 2026-12-07)

To avoid opening duplicate issues on `lefttosolve2/open-math-agents`, every audited erratum was checked live against the GitHub Issues Search API:

| Erratum | Target ID / Component | Existing Live GH Issue(s) | Recommended Action (Zero Duplicates) |
| :--- | :--- | :--- | :--- |
| **`E7` + `E8` (Systemic)** | `tools/lint.py` (`1,311` inline MP reductions across `840` problems; `226/229` unguarded `placeholders.json`) | **NONE (0 duplicates)** | **OPEN NEW `Checker:` ISSUE** from [`CHECKER_E7_E8_1311_inline_mp_and_placeholders.md`](CHECKER_E7_E8_1311_inline_mp_and_placeholders.md) |
| `E1` | `opg-order-invariant-queries` | `#195877` (open) | Add constructive EF-game repair & Lean 4.35.0 proof link as comment on `#195877` |
| `E2` | `wpc-hilbert-twelfth-problem` | `#197480`, `#171960` (open) | Add Curry–Howard polarity collapse & $\mathbb{Z}[x]$ cyclotomic repair comment on `#197480` |
| `E3` | `wpc-final-state-conjecture` | `#204345` (open) | Add `UnitaryEvolutionModel` non-vacuity repair comment on `#204345` |
| `E4` | `wp-manin-conjecture` | `#194884` (open) | Add repaired $n \ge 2$ exact $\mathbb{P}^1 \subset \mathbb{P}^2$ totient/linear growth theorem comment on `#194884` |
| `E5` | `wp-bost-conjecture` | `#204086` (open) | Add finite $T_1 \Rightarrow$ discrete $\Rightarrow$ connected $\le 1$ repair comment on `#204086` |
| `E6` | `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron` | `#198835` (open) | Add exact vacuity theorem ($\forall n \ge 3$) & 2D punctured-square witness comment on `#198835` |
| `E8` (Komlós) | `aist-optimal-komlos-constant` | `#193784` (open) | Reference in systemic `Checker:` issue; do not duplicate `#193784` |
| `E8` (`Erdos282`) | `Erdos282.erdos_282.variants.general` | `#212685` (open) | Reference in systemic `Checker:` issue; do not duplicate `#212685` |
| `E9` | External `KoaOkano` OEIS repo | External repo | Use [`ISSUE_E9_KoaOkano_oeis_errata.md`](ISSUE_E9_KoaOkano_oeis_errata.md) after checking external repo |
