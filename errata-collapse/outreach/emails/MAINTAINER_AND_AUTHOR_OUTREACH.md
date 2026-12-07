<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Constructive Maintainer & Author Outreach Kit

> **Human-in-the-Loop Dispatch Policy:** Per Playbook v1.3 and GitHub/community norms,
> all public GitHub issues and direct emails must be reviewed and dispatched explicitly
> by the human author (`Alexander Stephen Donahue`, `0_0@0thernes.art`) — never
> auto-spammed by an automated agent.

## 1. Email / Note to LeftToSolve Maintainers

**Subject:** Formal Statement-Fidelity Errata (E1--E7) and Constructive Treewidth-0 Collapse Proof for `lefttosolve2/open-math-agents` (`c9fb3b6d83a4`)

Dear LeftToSolve Maintainers,

Thank you for building and maintaining `open-math-agents` and `wiki.lefttosolve.com` in the open. During an independent formal verification audit of commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` (December 6, 2026), I identified six currently unflagged statement-fidelity defects (**E1--E6**) among proofs displayed as solved on the live wiki, together with a review-synchronization discrepancy (**E7**, including `mo-172723` marked `flagged` in `open_review.json` while `checked` in `community_review.json` and `solved` on the wiki):

- **E1 (`wpc-hilbert-twelfth-problem`, `@JosiahMcj`):** Unconstrained `Prop` fields in `AnalyticGenerator` allow a 6-line vacuous proof via `True`.
- **E2 (`wpc-final-state-conjecture`, `@ordinarybob`):** Universal quantification over unconstrained `PhysicalModel` allows an 8-line disproof via `evolvesTo := fun _ _ => False`.
- **E3 (`wp-bost-conjecture`, `@Tister`):** Missing `T2Space`/CW-complex and homotopy-invariance hypotheses allow a disproof via 2-point indiscrete space and `Finsupp`.
- **E4 (`wp-manin-conjecture`, `@whiteblueman`, `@fisherTURBOSACADO`):** Missing dimension guard `2 ≤ n` admits the 0-dimensional point `n = 1, d = 1, F = X 0` in `P^1(Q)`.
- **E5 (`wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron`, `@geoffreybyers`, `@grigiq`):** Precedence typo `j + 1 % n ≠ i` parses as `j + (1 % n) ≠ i`, forcing adjacent edges `(0, n-1)` disjoint at `v 0` (`∀ P, False`); parenthesizing `(j + 1) % n ≠ i` restores non-vacuity.
- **E6 (`opg-order-invariant-queries`):** Line 45 `letI := order; xs 0 < xs 1` on `Fin n` is silently shadowed by global `Fin.instLT`, causing `IsOrderInvariant phi` to be proved by `rfl` and yielding a false disproof of a true theorem on treewidth `k = 0`. In our companion zero-Mathlib Lean 4.35.0 repository (verified across all six Lean 4.35.0 kernels via `lake comparator --paranoid`), we both formally verify E1--E6 and provide a complete constructive proof of the repaired treewidth-0 order-invariant FO collapse theorem for all color counts and quantifier ranks.

Individual review-report drafts formatted to your `review-report.yml` template are ready for submission. Separately, in accordance with your `SECURITY.md`, I also have a private responsible-disclosure note regarding two checker-level soundness issues ready to submit through GitHub's Private Vulnerability Reporting tab whenever convenient.

Best regards,
Alexander Stephen Donahue
Independent Researcher, Spokane, WA, USA
ORCID: https://orcid.org/0009-0006-8168-9648
Email: 0_0@0thernes.art

---

## 2. Collegial Direct-Mention Summary for Statement / Proof Contributors

When posting the individual `review-report.yml` issues on `lefttosolve2/open-math-agents`, tag the credited contributor respectfully so they can review or submit a repaired statement PR:

| Erratum | Problem Slug | Credited GitHub Handle(s) | Draft File |
|---|---|---|---|
| E1 | `wpc-hilbert-twelfth-problem` | `@JosiahMcj` | `outreach/github_issues/E1_wpc_hilbert_twelfth_problem.md` |
| E2 | `wpc-final-state-conjecture` | `@ordinarybob` | `outreach/github_issues/E2_wpc_final_state_conjecture.md` |
| E3 | `wp-bost-conjecture` | `@Tister` | `outreach/github_issues/E3_wp_bost_conjecture.md` |
| E4 | `wp-manin-conjecture` | `@whiteblueman`, `@fisherTURBOSACADO` | `outreach/github_issues/E4_wp_manin_conjecture.md` |
| E5 | `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron` | `@geoffreybyers`, `@grigiq` | `outreach/github_issues/E5_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron.md` |
| E6 | `opg-order-invariant-queries` | upstream statement / PR author | `outreach/github_issues/E6_opg_order_invariant_queries.md` |
| E7 | `mo-172723`, `erdos-1011`, `oeis-a022292` | LeftToSolve maintainers | `outreach/github_issues/E7_wiki_review_contamination.md` |
