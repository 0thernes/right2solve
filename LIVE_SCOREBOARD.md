# Right2Solve × LeftToSolve — Live Multi-Agent Coordination Scoreboard

- **Generated (UTC):** `2026-12-08T03:54:16Z`
- **Identity:** `Alexander Stephen Donahue` (`@0thernes`, ORCID `0009-0006-8168-9648`)
- **Canonical Repo:** `https://github.com/0thernes/right2solve`
- **Epistemic Notice:** Independent scientific & forensic audit — not peer reviewed

> **Strict Score Separation (Rule R5–R6):** Live merged points on `lefttosolve.com` are
> tracked separately from locally verified, unsubmitted Lean proofs and from the
> entity-blind ORMEC-1000 benchmark.

## 1. Score & Potential Score Summary

| Metric | Current Verified Value | Target / Benchmark | Notes |
|---|---:|---:|---|
| **ORMEC-1000 Composite Score (`0thernes`)** | `83.33 / 100` | `26.84 / 100` (`marcusbuffett`) | Entity-blind 4-pillar score (`data/scorecard.json`) |
| **Live Merged LTS Leaderboard Points (`@0thernes`)** | `0` pts (`0` PRs) | `115,134` pts (`faddat` #1) | Strictly non-PR audit issues filed so far |
| **Live `@0thernes` OMA Audit Issues Filed** | `43` (`34` Review + `9` Infra) | `lefttosolve2/open-math-agents` | Logged in `data/lts_errata.json` |
| **Local Verified Lean 4.33.1 Sprint Proofs** | `15 / 15` (`38` theorems) | `+675` est. LTS pts if merged | Zero `sorry`, zero `native_decide`, verbatim axioms |
| **Top-100 Live-Unsolved Queue Potential** | `13 / 100` completed locally | `3,480` pts remaining (`4,000` total) | Filtered against `49,918` live solved IDs (`0` overlap) |
| **Original `KaprekarGlobal` Package (Open Prob. 4.2)** | `14` theorems (`6` choice-free) | `0` forbidden axioms | `leanchecker --fresh` + `VerifyAxioms.lean` PASS |
| **`right2solve` Repo Lean Corpus** | `426` `.lean` files / `15` Lake pkgs | `2001` theorem decls | Zero `sorry`/`admit`/`native_decide` outside challenge stubs |

## 2. Completed Local Proof Bank (DO NOT DUPLICATE)

All problem IDs below are **100% compiled and axiom-verified** in `research/lts-proof-sprint/proofs/`:

`mo-121887`, `mo-122345`, `mo-142302`, `mo-143909`, `mo-261948`, `mo-267199`, `mo-341407`, `mo-361251`, `mo-38044`, `mo-416421`, `mo-446552`, `mo-44918`, `mo-454133`, `mo-456764`, `mo-471764`

## 3. Next Unclaimed High-PPH Targets (Multi-Agent Claim Queue)

| Rank | Problem ID | Pool | Est. LTS Pts | Domain |
|---:|---|---|---:|---|
| 9 | `mo-499646` | `extra3` | None | Probability / Measure Theory |
| 12 | `mo-33359` | `extra3` | None | Algebraic Combinatorics |
| 16 | `mo-179168` | `extra3` | None | Linear Algebra / Combinatorics |
| 17 | `mo-21544` | `extra3` | None | Linear Algebra |
| 18 | `mo-230767` | `extra3` | None | Finite Fields |
| 19 | `mo-328366` | `extra3` | None | Convex Geometry |
| 20 | `mo-136548` | `extra3` | None | Algebra / Witt Vectors |
| 21 | `mo-364141` | `extra3` | None | Real Analysis / Inequalities |
| 22 | `mo-368964` | `extra3` | None | Lie / Geometric Group Theory |
| 23 | `mo-419631` | `extra3` | None | Group Theory |
| 24 | `mo-507444` | `extra3` | None | Representation Theory |
| 25 | `mo-97194` | `extra3` | None | Graph Theory |
| 26 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1` | `oma_reduction_step` | None | Finite Geometry (SAT) |
| 27 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2` | `oma_reduction_step` | None | Finite Geometry (SAT) |
| 28 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3` | `oma_reduction_step` | None | Finite Geometry (SAT) |

## 4. Parallel Agent Protocol

1. Pick an unclaimed `problem_id` from Section 3 (or mine a live-unsolved `extra3` ID absent from `completed_problem_ids` and `lts_solved_live.json`).
2. Write a self-contained Lean 4.33.1 proof under `research/lts-proof-sprint/proofs/<stem>.lean` obeying Rules 1–6 (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, trailing `#print axioms`).
3. Verify via `python research/lts-proof-sprint/scripts/compile_sprint.py <stem>`.
4. Refresh this scoreboard across both workspaces via `python scripts/update_live_scoreboard.py`.
