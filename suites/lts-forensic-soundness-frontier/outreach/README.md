<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Constructive Scholarly Outreach Dossier & Upstream Errata Index

All erratum notices below are strictly factual, collegial, reproducible from SHA-256-pinned snapshots (OMA commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`, 2026-12-06), and backed by 6-kernel zero-`Classical.choice` Lean 4.35.0 proofs.

> **Dispatch Safety Policy:** None of these notices or emails have been dispatched automatically. External GitHub issues require refreshing the local `gh` OAuth token (`gh auth login`), and external emails require explicit approval from Alexander Stephen Donahue (`0_0@0thernes.art`) before sending.

## Target Index

| # | Target Platform / Recipient | Subject | Draft File | Companion Patch |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `github.com/lefttosolve2/open-math-agents` | Erratum: `mo-474314` `graphG` has exact vertex connectivity 3 (`cut = [inl 0, inl 1, inl 2]`), not 7-connected | [`github_issues/01_mo474314_connectivity_erratum.md`](github_issues/01_mo474314_connectivity_erratum.md) | `lean/LtsFrontier/Mo474314Refutation.lean` |
| 2 | `github.com/lefttosolve2/open-math-agents` & `lefttosolve.com` | Bug report: HTTP 404 dead proof link (`proofs/opg-alexas-conjecture-on-primality.lean`) on `/papers` and `/papers/wanted` | [`github_issues/02_dead_proof_link_opg_alexas.md`](github_issues/02_dead_proof_link_opg_alexas.md) | — |
| 3 | `github.com/lefttosolve2/open-math-agents` | Soundness hardening: disable `autoImplicit`, reject `Or.inr` misformalization silently closing open headlines, add multi-kernel verification | [`github_issues/03_pipeline_soundness_autoimplicit_multikernel.md`](github_issues/03_pipeline_soundness_autoimplicit_multikernel.md) | [`../patches/01_oma_tools_check_multikernel_no_autoimplicit.patch`](../patches/01_oma_tools_check_multikernel_no_autoimplicit.patch) |
| 4 | `github.com/lefttosolve2/open-math-agents` | Constructive contribution: Zero-`Classical.choice` Lean 4.35.0 formalizations for `OEIS A164735` (3-cycles), `OEIS A164736` (5-cycles), 7-cycles, and homogeneous dichotomy | [`github_issues/04_oeis_a164735_a164736_kaprekar_contributions.md`](github_issues/04_oeis_a164735_a164736_kaprekar_contributions.md) | `lean/LtsFrontier/Kaprekar*.lean` |
| 5 | `wiki.lefttosolve.com` (Guillaume Baud / wiki maintainers) | Critical indexer bug: 353 prefix-truncation collisions + 43 namespace captures = 396/1,036 (38.22%) reuse false positives & 18/22 (81.82%) `openNeeded=0` collapse | [`wiki_erratum_guillaume_baud.md`](wiki_erratum_guillaume_baud.md) | [`../patches/02_wiki_full_ast_qualified_signature_hash.patch`](../patches/02_wiki_full_ast_qualified_signature_hash.patch) |
| 6 | Zenodo `10.5281/zenodo.24770135` authors (`litangking`, `bian, yv`, et al.) | Scholarly erratum notice clarifying scope (`delta(G)=7`, `kappa(G)=3`, `lambda_2` 7.824x collapse; MO 474314 remains open) | [`zenodo_author_notices/01_zenodo_24770135_litangking_bian_yv.md`](zenodo_author_notices/01_zenodo_24770135_litangking_bian_yv.md) | — |
| 7 | Zenodo depositor `Toolbloxindex` (Tomás Correia) | Constructive archive hygiene notice: 28/49 latest LeftToSolve Zenodo DOIs absent from OMA `HEAD` (`bbebac78`) | [`zenodo_author_notices/02_zenodo_toolbloxindex_tomas_correia.md`](zenodo_author_notices/02_zenodo_toolbloxindex_tomas_correia.md) | — |

## Ready-to-Run GitHub CLI Commands (After `gh auth login`)

```bash
gh issue create -R lefttosolve2/open-math-agents   --title "[Erratum] mo-474314: graphG has vertex connectivity kappa(G) = 3 (not 7-connected); MO 474314 remains open"   --body-file outreach/github_issues/01_mo474314_connectivity_erratum.md

gh issue create -R lefttosolve2/open-math-agents   --title "[Bug] Dead HTTP 404 proof link on /papers and /papers/wanted (opg-alexas-conjecture-on-primality.lean)"   --body-file outreach/github_issues/02_dead_proof_link_opg_alexas.md

gh issue create -R lefttosolve2/open-math-agents   --title "[Soundness] Pipeline hardening: disable autoImplicit, guard Or.inr disjunctions, and add independent kernel check"   --body-file outreach/github_issues/03_pipeline_soundness_autoimplicit_multikernel.md

gh issue create -R lefttosolve2/open-math-agents   --title "[Contribution] Zero-Classical.choice Lean 4.35.0 proofs for OEIS A164735, OEIS A164736, and Kaprekar Homogeneous Dichotomy"   --body-file outreach/github_issues/04_oeis_a164735_a164736_kaprekar_contributions.md
```
