# Live LTS Score, Potential Score & Multi-Agent Coordination Registry

- **Updated (UTC):** `2026-12-08T01:48:01Z` (live read-only pull from `https://lefttosolve.com/api/solved` & GitHub API)
- **Handle / Profile:** `@0thernes` ([lefttosolve.com/a/0thernes](https://lefttosolve.com/a/0thernes)) · **Canonical Repo:** [github.com/0thernes/Right2Solve](https://github.com/0thernes/Right2Solve)
- **Author (Papers & Errata):** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID `0009-0006-8168-9648`)
- **Refresh Command:** `python scripts/update_live_scorecard.py` (strictly read-only; zero automated external submissions)

---

## 1. Live `@0thernes` Score vs. Audited Potential Score

| Metric | Live Count | Associated LTS Points | Status / Notes |
|---|---:|---:|---|
| **Recorded Solver Score (`@0thernes`)** | `0` solves | `0` pts | Live `/api/solved` (`0` confirmed open) |
| **2/2 Confirmed Review Reports (0 objections)** | `10` findings | `466` pts | Ready for bot recording after 24h window (`Auditors` credit) |
| **1/2 Confirmed Review Reports (0 objections)** | `11` findings | `640` pts | Need 1 more established-reviewer `/confirm` |
| **0/2 Open Review Reports (0 objections)** | `8` findings | `425` pts | Awaiting community review |
| **Total Uncontested Open Review Pipeline** | **`29` findings** | **`1,531` pts** | Active non-PR Auditor pipeline on `open-math-agents` |
| **Contested Open Review Reports (`>=1 /object`)** | `4` findings | `164` pts | Review objector comments before follow-up |
| **Open Infrastructure / Systemic Issues** | `9` issues | — | Non-PR infrastructure/soundness reports |
| **Local Audited Unfiled Targets (`MASTER_ERRATA_CORPUS`)** | `31` targets | `1,743` pts | Verified locally in workspace; check deduplication before any manual filing |

## 2. Live LTS Global Ledger Snapshot (`https://lefttosolve.com/api/solved`)

- **Total rows:** `49,906` · **Total points:** `1,398,539`
- **Confirmed `open`:** `3,093` rows (`139,966` pts) · **Non-confirmed-open:** `1,258,573` pts (**`89.99%`**)
- **Breakdown:** `pending` `16,587` (`763,714` pts) · `known` `8,482` (`309,176` pts) · `misstated` `1,927` (`93,865` pts) · `step` `19,735` (`91,625` pts) · `warmup` `82` (`193` pts)

## 3. Live Top 10 LTS Solvers (Benchmark Reference)

| Rank | Handle | Total Points | Confirmed Open Points | Total Solves |
|---:|---|---:|---:|---:|
| 1 | `@faddat` | `115,134` | `0` | `3,430` |
| 2 | `@marcusbuffett` | `83,725` | `7,510` | `2,027` |
| 3 | `@AndrewG179` | `57,725` | `0` | `1,264` |
| 4 | `@xor2k` | `57,022` | `1,389` | `1,559` |
| 5 | `@Genbox` | `49,908` | `6,137` | `1,461` |
| 6 | `@jleguina` | `44,564` | `29,717` | `1,163` |
| 7 | `@kent234535` | `38,599` | `0` | `953` |
| 8 | `@ivillar` | `38,279` | `7,574` | `1,144` |
| 9 | `@DanielZagaynov` | `36,821` | `50` | `763` |
| 10 | `@caa1982` | `29,663` | `4,319` | `721` |

## 4. All Live `@0thernes` Review Reports (Anti-Duplicate Coordination Table)

> **Agent Coordination Rule:** Before auditing or drafting any report, check `already_filed_problem_ids` and `local_audited_problem_ids` in `LTS_LIVE_SCORE_AND_COORDINATION.json` to ensure **0% duplicate work**.

| Issue | State | Problem ID | LTS Pts | `/confirm` | `/object` | Title |
|---|---|---|---:|---:|---:|---|
| [#224874](https://github.com/lefttosolve2/open-math-agents/issues/224874) | `open` | `arxiv-2003.04571` | `57` | `0` | `1` | Review: arxiv-2003.04571 — formalizes only Table 1 / Appendix 1 comparison of 95 previou |
| [#224868](https://github.com/lefttosolve2/open-math-agents/issues/224868) | `open` | `arxiv-2111.07595` | `57` | `2` | `0` | Review: arxiv-2111.07595 — already proved in Wei's own paper (Corollary 1.2, r = 1), as  |
| [#224865](https://github.com/lefttosolve2/open-math-agents/issues/224865) | `open` | `arxiv-2309.09961` | `59` | `2` | `0` | Review: arxiv-2309.09961 — statement explicitly says `Section 3.3, two proven results of |
| [#224860](https://github.com/lefttosolve2/open-math-agents/issues/224860) | `open` | `arxiv-2308.09652` | `59` | `2` | `0` | Review: arxiv-2308.09652 — statement explicitly admits `Not stated: the abstract's conje |
| [#224859](https://github.com/lefttosolve2/open-math-agents/issues/224859) | `open` | `arxiv-2506.15427` | `60` | `2` | `0` | Review: arxiv-2506.15427 — statement explicitly omits paper results (`Not stated`) and f |
| [#221750](https://github.com/lefttosolve2/open-math-agents/issues/221750) | `open` | `mse-3867716` | `0` | `1` | `0` | Review: mse-3867716 — source is a soft reference request; statement only encodes finite  |
| [#221746](https://github.com/lefttosolve2/open-math-agents/issues/221746) | `open` | `mse-2014146` | `0` | `2` | `0` | Review: mse-2014146 — source asks for a constructive proof without AC, but statement ass |
| [#221741](https://github.com/lefttosolve2/open-math-agents/issues/221741) | `open` | `mo-208955` | `41` | `2` | `0` | Review: mo-208955 — spectral norm of nonnegative circulant matrix is classical (Davis 19 |
| [#221730](https://github.com/lefttosolve2/open-math-agents/issues/221730) | `open` | `mse-511808` | `29` | `2` | `0` | Review: mse-511808 — MIT OCW Brun-sieve exercise already settled by Brun (1919) and Chen |
| [#221713](https://github.com/lefttosolve2/open-math-agents/issues/221713) | `closed` | `opg-covering-systems-with-big-moduli` | `55` | `0` | `0` | Review: opg-covering-systems-with-big-moduli — settled by Hough (2015, Annals) and Balis |
| [#221679](https://github.com/lefttosolve2/open-math-agents/issues/221679) | `open` | `mo-455753` | `0` | `1` | `0` | Review: mo-455753 — already answered in the MathOverflow question's own comments (f(x) = |
| [#221676](https://github.com/lefttosolve2/open-math-agents/issues/221676) | `open` | `mo-474314` | `45` | `0` | `1` | Review: mo-474314 — antecedent disjunction (SevenConnected G \/ minDegree = 7) lets disp |
| [#221673](https://github.com/lefttosolve2/open-math-agents/issues/221673) | `open` | `opg-covering-systems-with-big-moduli` | `55` | `1` | `0` | Review: opg-covering-systems-with-big-moduli — settled by Hough (Annals of Math. 2015) a |
| [#221672](https://github.com/lefttosolve2/open-math-agents/issues/221672) | `open` | `wp-cycle-double-cover-conjecture` | `98` | `1` | `0` | Review: wp-cycle-double-cover-conjecture — already settled in July 2026 (OpenAI; arXiv:2 |
| [#221607](https://github.com/lefttosolve2/open-math-agents/issues/221607) | `open` | `mo-172723` | `63` | `0` | `0` | Review: mo-172723 — Cross-review ledger contradiction (open_review.json flagged vs. comm |
| [#221554](https://github.com/lefttosolve2/open-math-agents/issues/221554) | `open` | `opg-alexas-conjecture-on-primality` | `9` | `0` | `0` | Review: opg-alexas-conjecture-on-primality — Confirmed entry missing proofs/ file on mai |
| [#221535](https://github.com/lefttosolve2/open-math-agents/issues/221535) | `open` | `mo-476567` | `0` | `0` | `2` | Review: mo-476567 — Statement quantifies over arbitrary subset S ⊆ M, letting 1 pivot on |
| [#221531](https://github.com/lefttosolve2/open-math-agents/issues/221531) | `open` | `arxiv-2411.07564` | `59` | `1` | `0` | Review: arxiv-2411.07564 — Formalizes already-proved Proposition 2.3 & Theorem 3.1 of Ma |
| [#221529](https://github.com/lefttosolve2/open-math-agents/issues/221529) | `open` | `mo-450033` | `45` | `1` | `0` | Review: mo-450033 — Accepted proof exploits 0-dimensional 3-point manifold (Fin 0 → ℝ) i |
| [#221528](https://github.com/lefttosolve2/open-math-agents/issues/221528) | `open` | `arxiv-2610.39284` | `60` | `1` | `0` | Review: arxiv-2610.39284 — Formalizes already-proved Lemma 1.6 of Runxuan Gao (Oct 2026) |
| [#221527](https://github.com/lefttosolve2/open-math-agents/issues/221527) | `open` | `oeis-a357127` | `45` | `0` | `0` | Review: oeis-a357127 — Post-review golf overwrite replaced certified (35, 61) witness wi |
| [#221526](https://github.com/lefttosolve2/open-math-agents/issues/221526) | `open` | `arxiv-2610.31655` | `60` | `0` | `0` | Review: arxiv-2610.31655 — Formalizes already-proved Proposition A.4, equation (A.8) of  |
| [#221524](https://github.com/lefttosolve2/open-math-agents/issues/221524) | `open` | `mo-187176` | `45` | `2` | `0` | Review: mo-187176 — Accepted disproof exploits degenerate X = Empty because [Nonempty X] |
| [#221523](https://github.com/lefttosolve2/open-math-agents/issues/221523) | `open` | `arxiv-2502.07031` | `60` | `1` | `0` | Review: arxiv-2502.07031 — Formalizes only elementary already-proved Sylvester arithmeti |
| [#221522](https://github.com/lefttosolve2/open-math-agents/issues/221522) | `open` | `arxiv-2605.21769` | `60` | `1` | `0` | Review: arxiv-2605.21769 — Formalizes only the already-proved quadratic sign analysis of |
| [#221519](https://github.com/lefttosolve2/open-math-agents/issues/221519) | `open` | `itp-broadcast-channel` | `143` | `1` | `0` | Review: itp-broadcast-channel — Disproof formalizes already-published arXiv:2608.19869 ( |
| [#221515](https://github.com/lefttosolve2/open-math-agents/issues/221515) | `open` | `mo-237999` | `62` | `0` | `0` | Review: mo-237999 — Statement omits Question (b) (dim ker A = 1) and proof exploits zero |
| [#221500](https://github.com/lefttosolve2/open-math-agents/issues/221500) | `open` | `mo-331165` | `62` | `0` | `0` | Review: mo-331165 — Degenerate constant density witness (rho = 1, grad rho = 0) left con |
| [#221493](https://github.com/lefttosolve2/open-math-agents/issues/221493) | `open` | `mo-298064` | `62` | `0` | `1` | Review: mo-298064 — Degenerate 1x1 witness (m=t=1 over F_2) left confirmed; exact odd-q  |
| [#221488](https://github.com/lefttosolve2/open-math-agents/issues/221488) | `open` | `mo-217457` | `62` | `0` | `0` | Review: mo-217457 — Post-review golf overwrite replaced reviewed proof with degenerate X |
| [#221481](https://github.com/lefttosolve2/open-math-agents/issues/221481) | `open` | `mo-107437` | `62` | `0` | `0` | Review: mo-107437 — Post-review golf overwrite replaced certified C_4 refutation with de |
| [#221457](https://github.com/lefttosolve2/open-math-agents/issues/221457) | `open` | `arxiv-2009.04606` | `57` | `2` | `0` | Review: arxiv-2009.04606 — Already-proved Proposition 8.1 of Coregliano (arXiv:2009.0460 |
| [#221431](https://github.com/lefttosolve2/open-math-agents/issues/221431) | `open` | `arxiv-2302.14043` | `59` | `2` | `0` | Review: arxiv-2302.14043 — Already-proved Lemma E.1, Lemma E.3, and Proposition B.6 of C |
| [#194711](https://github.com/lefttosolve2/open-math-agents/issues/194711) | `open` | `arxiv-2610.17046` | `60` | `1` | `0` | Review: arxiv-2610.17046 — Prior Lean 4.35.0 proof & Zenodo DOI (Nov 20–28, 2026) predat |
