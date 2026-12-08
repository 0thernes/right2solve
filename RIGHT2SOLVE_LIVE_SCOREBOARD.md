# Right2Solve Live Multi-Agent Coordination Scoreboard

> **Generated UTC:** `2026-12-08T02:13:50Z` | **LTS Data Source:** `snapshot:live_solved_now.json` | **Handle:** `@0thernes` (Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`)
> **Epistemic Integrity Rule (R5–R6):** Actual credited LTS points come strictly from live `lefttosolve.com/api/solved`. Modeled/audited point equivalents below are **NOT** credited live points until submitted via official channels (`review-report.yml` issues or `tools/check.sh`-verified proofs).

---

## 1. Live Score vs. Audited & Potential Score Summary

| Metric | Value | Source / Basis |
|---|---:|---|
| **Actual Live Credited LTS Points (`@0thernes`)** | **`0` pts** (`0` rows) | Live `https://lefttosolve.com/api/solved` |
| **Registry Machine-Checked Open Errata Value (`F01`–`F16`)** | **`1,036` pts** (`14` / `16` open findings) | Exact live LTS points on `findings/registry.json` targets |
| **Prepared Drop-In Replacement Value (`lts-compat/`)** | **`107` pts** (`2` files: `oeis-a357127`, `oeis-a298076`) | Pending upstream `tools/check.sh` execution |
| **Full Multi-Pillar Audited Corpus Live LTS Value** | **`6,894` pts** (`113` live rows across `180` claimed IDs) | Deduplicated across all `errata/`, `research/`, `findings/` |
| **Right2Solve Verified Zero-Mathlib Lean 4 Corpus** | **`1,844` theorems** across `12` Lake packages (`141` proof files) | `scripts/lean_hygiene.py` (`0` sorry / admit / native_decide / custom axioms) |
| **Live LTS Benchmark: `#10` Confirmed-Open** | `3,386` open pts | `Salofe` (`outcome = open` only) |
| **Live LTS Benchmark: `#1` Confirmed-Open** | `29,717` open pts | `jleguina` (`outcome = open` only) |
| **Live LTS Benchmark: `#1` Raw Overall (0 confirmed open!)** | `115,134` raw pts | `faddat` (`0` confirmed-open solves) |

---

## 2. Live LeftToSolve Platform Ledger Snapshot

- **Total merged entries:** `49,906` | **Total points:** `1,398,539` | **Unique contributors:** `1,487`
- **Non-confirmed-open point share:** **`1,258,573 / 1,398,539` (`89.99%`)**

| Outcome | Entries | Points | Point Share |
|---|---:|---:|---:|
| `step` | `19,735` | `91,625` | `6.55%` |
| `pending` | `16,593` | `764,019` | `54.63%` |
| `known` | `8,476` | `308,871` | `22.09%` |
| `open` | `3,093` | `139,966` | `10.01%` |
| `misstated` | `1,927` | `93,865` | `6.71%` |
| `warmup` | `82` | `193` | `0.01%` |

---

## 3. Machine-Checked Registry Findings (`findings/registry.json`, `F01`–`F16`)

| ID | LTS Target | Kind | Status | Live Outcome | Live Pts | Drop-In |
|---|---|---|---|---|---:|---|
| `F01` | `mo-107437` | `degenerate_witness` | `open` | `open` | `62` | `no` |
| `F02` | `mo-298064` | `degenerate_witness` | `open` | `open` | `62` | `no` |
| `F03` | `mo-217457` | `degenerate_witness` | `open` | `open` | `62` | `no` |
| `F04` | `mo-331165` | `degenerate_witness` | `open` | `open` | `62` | `no` |
| `F05` | `oeis-a357127` | `degenerate_witness` | `open` | `open` | `45` | `prepared` |
| `F06` | `mo-137989` | `counterexample` | `open` | `open` | `62` | `no` |
| `F07` | `oeis-a221902` | `vacuous_hypothesis` | `open` | `unmatched` | `0` | `no` |
| `F08` | `mo-263955` | `vacuous_hypothesis` | `open` | `pending` | `62` | `no` |
| `F09` | `erdos-689` | `erratum_or_typo` | `open` | `pending` | `59` | `no` |
| `F10` | `mo-474314` | `statement_drift` | `no_longer_applies` | `pending` | `45` | `no` |
| `F11` | `wp-what-is-the-smallest-skewes-s-number` | `statement_drift` | `no_longer_applies` | `pending` | `96` | `no` |
| `F12` | `oeis-a298076` | `degenerate_witness` | `open` | `open` | `62` | `prepared` |
| `F13` | `wpc-hilbert-twelfth-problem` | `vacuous_hypothesis` | `open` | `pending` | `162` | `no` |
| `F14` | `wpc-final-state-conjecture` | `vacuous_hypothesis` | `open` | `pending` | `144` | `no` |
| `F15` | `wp-first-order-theories` | `degenerate_witness` | `open` | `pending` | `96` | `no` |
| `F16` | `wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true` | `degenerate_witness` | `open` | `pending` | `96` | `no` |

---

## 4. All Verified Lean 4 Lake Packages in `0thernes/right2solve`

| Lake Package Directory | Proof Files | Proved Theorems/Lemmas |
|---|---:|---:|
| `errata/ame-sovereign-errata/lean` | `13` | `95` |
| `errata/causality-quandle-s4-tower/lean` | `12` | `204` |
| `errata/formal-errata-frontier/lean` | `14` | `240` |
| `errata/formal-errata-sentinel/lean` | `10` | `94` |
| `errata-collapse/lean` | `16` | `163` |
| `lean` | `7` | `52` |
| `research/autoimplicit-covering-frontier/lean` | `9` | `106` |
| `research/chebyshev-erdos-errata/lean` | `11` | `168` |
| `research/epistemic-collapse-frontier/lean` | `13` | `207` |
| `research/forensic-errata-frontier/lean` | `15` | `200` |
| `research/spectral-errata-atlas/lean` | `11` | `112` |
| `suites/lts-forensic-soundness-frontier/lean` | `10` | `203` |

---

## 5. Multi-Agent Coordination Queue — Next Unclaimed High-Point Targets

Agents working in parallel MUST check `RIGHT2SOLVE_LIVE_SCOREBOARD.json` (`registry_findings` + `claimed_ids`) before claiming a target to guarantee zero duplicate effort.

### Unclaimed High-Point Pending Targets (`>= 89` pts)

| Pts | Polarity | Handle | Target ID | Upstream PR |
|---:|---|---|---|---|
| `125` | `disproof` | `YOHSUKE-TAKAHASHI` | `itp-relay-channel` | https://github.com/lefttosolve2/open-math-agents/pull/40259 |
| `102` | `proof` | `ChimdinduDenalexOrakwue` | `opg-3-decomposition-conjecture` | https://github.com/lefttosolve2/open-math-agents/pull/207750 |
| `98` | `proof` | `jbasdekis7` | `aist-border-rank-3x3-matrix-multiplication` | https://github.com/lefttosolve2/open-math-agents/pull/217860 |
| `93` | `proof` | `xor2k` | `opg-fixed-point-logic-with-counting` | https://github.com/lefttosolve2/open-math-agents/pull/179213 |
| `89` | `proof` | `marcusbuffett` | `arxiv-1806.10878` | https://github.com/lefttosolve2/open-math-agents/pull/57365 |
| `89` | `proof` | `marcusbuffett` | `arxiv-1901.09258` | https://github.com/lefttosolve2/open-math-agents/pull/60198 |
| `89` | `proof` | `marcusbuffett` | `arxiv-1906.01229` | https://github.com/lefttosolve2/open-math-agents/pull/59127 |
| `89` | `proof` | `marcusbuffett` | `arxiv-1910.09751` | https://github.com/lefttosolve2/open-math-agents/pull/58705 |
| `89` | `disproof` | `marcusbuffett` | `arxiv-2001.05138` | https://github.com/lefttosolve2/open-math-agents/pull/57730 |
| `89` | `proof` | `alireza-karimi` | `arxiv-2001.11011` | https://github.com/lefttosolve2/open-math-agents/pull/59779 |
| `89` | `disproof` | `ishaanko` | `arxiv-2006.01502` | https://github.com/lefttosolve2/open-math-agents/pull/63969 |
| `89` | `proof` | `marcusbuffett` | `arxiv-2008.03163` | https://github.com/lefttosolve2/open-math-agents/pull/65482 |

### Unclaimed High-Point Confirmed-Open Targets (`>= 62` pts)

| Pts | Polarity | Handle | Target ID | Upstream PR |
|---:|---|---|---|---|
| `140` | `proof` | `AbelCz` | `tarski-finite-basis-semigroups` | https://github.com/lefttosolve2/open-math-agents/pull/29945 |
| `132` | `disproof` | `YOHSUKE-TAKAHASHI` | `itp-entropy-region` | https://github.com/lefttosolve2/open-math-agents/pull/34235 |
| `99` | `proof` | `pmaster` | `burdzy-synchronous-coupling-exterior-of-disc` | https://github.com/lefttosolve2/open-math-agents/pull/48795 |
| `92` | `proof` | `coracle-us` | `opg-a-conjecture-about-direct-product-of-funcoids` | https://github.com/lefttosolve2/open-math-agents/pull/36502 |
| `92` | `disproof` | `KoaOkano` | `opg-a-funcoid-related-to-directed-topological-spaces` | https://github.com/lefttosolve2/open-math-agents/pull/14318 |
| `92` | `disproof` | `dk8827` | `opg-atomicity-of-the-poset-of-multifuncoids-0` | https://github.com/lefttosolve2/open-math-agents/pull/14553 |
| `92` | `disproof` | `AkiRA-COM-FP` | `opg-outward-reloid-of-composition-vs-composition-of-outward-reloids` | https://github.com/lefttosolve2/open-math-agents/pull/14753 |
| `92` | `proof` | `marcusbuffett` | `opg-switching-reconstruction-of-digraphs` | https://github.com/lefttosolve2/open-math-agents/pull/30488 |
| `89` | `proof` | `ricnov` | `arxiv-1801.06737` | https://github.com/lefttosolve2/open-math-agents/pull/16417 |
| `89` | `disproof` | `grp06` | `arxiv-1803.00823` | https://github.com/lefttosolve2/open-math-agents/pull/14496 |
| `89` | `proof` | `tatashbar` | `arxiv-1810.07219` | https://github.com/lefttosolve2/open-math-agents/pull/25226 |
| `89` | `proof` | `rleshner` | `arxiv-2008.10398` | https://github.com/lefttosolve2/open-math-agents/pull/6635 |

---

### Refresh Command
```bash
python scripts/update_live_scoreboard.py
```
