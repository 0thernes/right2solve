> Archived copy of the root README as of version 1.3.0, kept so the longer pillar writeup is not discarded. Counts in this file belong to that writeup. The live root README is checked by `scripts/render_readme.py`.

# Right2Solve (`0thernes/Right2Solve`)

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(108%20theorems%2C%200%20Choice)-2c6cb0.svg)](lean/lean-toolchain)
[![Six Kernels](https://img.shields.io/badge/Lean%20Kernels-6%2F6%20PASS-brightgreen.svg)](errata/causality-quandle-s4-tower/results/six_kernels_report.json)
[![Polyglot Oracles](https://img.shields.io/badge/Polyglot%20Engines-9%2F9%20PASS%20(6%2F6%20mutants)-2a7f62.svg)](errata/causality-quandle-s4-tower/results/all_oracles_summary.json)
[![Version](https://img.shields.io/badge/version-1.3.0-informational.svg)](VERSION)
[![License: Apache-2.0](https://img.shields.io/badge/code-Apache--2.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/papers%20%26%20docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

> **Independent scientific & forensic audit — not peer reviewed.** `0 / 2,000` Mega-Atlas grand problems retired; `0` Clay Millennium Prizes claimed. See [LIMITATIONS.md](LIMITATIONS.md) for full epistemic boundaries and where `lefttosolve.com` wins.

Entity-blind formal benchmarking platform, **108 zero-Mathlib zero-`Classical.choice` Lean 4.35.0 theorems** verified across six independent Lean kernels (`48` ORMEC scoring/conservation theorems + `60` spacetime-causality quandle $S_4$ tower & live Dec 7 LTS errata theorems), passive web/SRE forensic counter-architecture, nine polyglot/companion engines, and two frozen Tectonic AMS-LaTeX preprints (23-page audit monograph + 9-page causality-quandle discovery paper) auditing `lefttosolve.com` (`open-math-agents`) under GitHub / LTS handle **`0thernes`** ([`lefttosolve.com/a/0thernes`](https://lefttosolve.com/a/0thernes)).

- **Maintenance status:** `active-development` (`v1.3.0`, published to `https://github.com/0thernes/right2solve` `main` — 43 live zero-PR `@0thernes` OMA issues, 16 frozen publication PDFs in `dist/`, 6-kernel Lean 4.35.0 proofs across Pillars I–IV including Wave-6 `autoimplicit-covering-frontier`, 6-engine polyglot parity including hand-written x86-64 NASM Assembly with 6/6 mutation kills, Next.js 16 production showcase, and SHA-256 + DigiCert RFC 3161 TSA provenance).
- **Author & Maintainer:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`)
- **Dual Open License:** Code (`web/`, `lean/`, `scripts/`, `.github/`) under [`Apache-2.0`](LICENSE); manuscripts, PDFs, datasets, and documentation (`paper/`, `dist/`, `docs/`, `data/`, `README.md`) under [`CC-BY-4.0`](LICENSE-DOCS).

![Entity-Blind ORMEC Composite Comparison](paper/figures/fig1_ormec_composite.png)

## Verified Headline Receipts

Every locally verifiable claim (`C01`–`C12`) is audited in [`CLAIMS.md`](CLAIMS.md) with exact commands, exit codes, and falsification conditions (`Refuted if`); external public-release origins (`https://right2solve.com` live DNS, public GitHub Release `v1.0.0`, Software Heritage SWHID, external Zenodo DOI) remain explicitly marked `pending_public_release`.

| Pillar | Verified Result | Primary Artifact / Proof |
|---|---|---|
| **Lean 4.35.0 Formal Suite** | `48 / 48` audited declarations strictly in `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` custom axioms, `autoImplicit = false`, zero Mathlib | [`lean/AXIOMS_VERBATIM.txt`](lean/AXIOMS_VERBATIM.txt), [`lean/comparator.json`](lean/comparator.json) |
| **Multi-Kernel Verification** | `6 / 6` local kernels passed (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`); sandboxed Ubuntu `bwrap` `lake check`/`comparator` wired in CI | [`scripts/verify_lean_six_kernels.sh`](scripts/verify_lean_six_kernels.sh), [`.github/workflows/ci.yml`](.github/workflows/ci.yml) |
| **Entity-Blind ORMEC Algebra** | Standard `(30, 30, 25, 15)`: `0thernes = 83,325` (`83.325 / 100`) vs `marcusbuffett = 26,840` (`26.840`, `> 3.10x`), `jleguina = 25,685` (`25.685`, `> 3.24x`); strict dominance across all `154,751` integer simplex weight vectors with `wC <= 50` (`min_margin = 500`) | [`lean/Right2SolveScoring/Dominance.lean`](lean/Right2SolveScoring/Dominance.lean), [`scripts/verify_scoring_oracle.py`](scripts/verify_scoring_oracle.py), [`web/src/lib/scoring.ts`](web/src/lib/scoring.ts) |
| **Honest Speed Crossover** | At pure throughput weight `wC = 100` (`(0, 0, 0, 100)`), `jleguina = 71,900` and `marcusbuffett = 71,600` strictly beat `0thernes = 3,700` (plus sharp refutation at `wC = 51`) — kernel-proved in Lean | [`lean/Right2SolveScoring/AdversarialTests.lean`](lean/Right2SolveScoring/AdversarialTests.lean) |
| **LTS Ledger Conservation** | Exact accounting on `35,558` PRs & `954,140` points (`87.19%` non-confirmed-open points, `23.05%` flagged defect rate, `94.48%` arXiv non-novel rate, `100.0%` Wikipedia zero-confirmed rate) across `1,237` solvers (`Top-25` + Research Top-10 named, rest `solver_#NNNN`) | [`data/scorecard.json`](data/scorecard.json), [`data/solvers.json`](data/solvers.json), [`lean/Right2SolveScoring/LedgerConservation.lean`](lean/Right2SolveScoring/LedgerConservation.lean) |
| **Dual 10-Class Rule R7 Audit** | `52` strictly unique single-class findings (`32` Math/Formal + `20` Passive Cyber/SRE/Web), every one of the 10 Rule R7 classes populated in both domains | [`data/audit.json`](data/audit.json) |
| **Hardened Next.js 16 Platform** | All 7 routes (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`) + 7 `/api/*` endpoints + machine discovery verified locally via `next build` + Playwright E2E (`0` broken links, `0` console/CSP errors, Grade A+ headers, `375px` mobile zero-overflow, Dual-Voice parity) | [`web/`](web/), [`api/openapi.yaml`](api/openapi.yaml), [`web/tests/e2e.spec.ts`](web/tests/e2e.spec.ts) |
| **23-Page AMS-LaTeX Monograph** | Frozen PDF (`726,858 B`, 23 pages, `0` undefined refs/citations, `0.00 pt` overfull/underfull hboxes), SHA-256 `6d81e996973c7681e4ba29cea0bf86e39aa90e0d0d7574a8819d35e6847c732a` (byte-identical in `dist/` and `web/public/paper/`); clean-room `arxiv_submission.tar.gz` (`489,111 B`, SHA-256 `a258b1b6a117581e707a7f3c5355832dca0c28474c4f06c0598bf1f32af80c29`) | [`dist/Donahue_2026_right2solve_forensic_audit.pdf`](dist/Donahue_2026_right2solve_forensic_audit.pdf), [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz) |
| **Cryptographic Provenance** | Deterministic LF-only `CHECKSUMS.sha256` == `MANIFEST.sha256` + DigiCert RFC 3161 TSA timestamp (`MANIFEST.sha256.tsr`) + informational GitHub Actions SLSA `attest-build-provenance@v2` | [`CHECKSUMS.sha256`](CHECKSUMS.sha256), [`MANIFEST.sha256`](MANIFEST.sha256), [`MANIFEST.sha256.tsr`](MANIFEST.sha256.tsr) |

## Pillar II — New Major Discovery: Spacetime-Causality Quandles ($S_4$ $16^m$ Tower) & Live Dec 7 LTS Errata (`v1.1.0`)

Integrated in [`errata/causality-quandle-s4-tower/`](errata/causality-quandle-s4-tower/) with zero target overlap against Pillar I or prior sub-repos (frozen 9-page AMS-LaTeX preprint: [`dist/Donahue_2026_lts_causality_errata_frontier.pdf`](dist/Donahue_2026_lts_causality_errata_frontier.pdf), clean-room arXiv bundle: [`dist/arxiv_submission_causality_s4.tar.gz`](dist/arxiv_submission_causality_s4.tar.gz)):

| Discovery / Erratum | Verified Mathematical & Engineering Result | Artifacts |
|---|---|---|
| **Exact Dihedral Formula & Fan Errata** | Proves $|\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(D_n))| = n^3+3n^2+4n$ ($n$ odd) / $n^3+6n^2+16n$ ($n$ even), giving `66, 224, 220, 528, 518` for $D_3 \dots D_7$ and refuting all five counts (`48, 176, 160, 384, 392`) in Fan (`arXiv:2509.03544v1`). | `errata/causality-quandle-s4-tower/lean/LtsCausality/GroupCore.lean` |
| **Universal Central-by-Metabelian No-Go** | Proves every group with $[G'', G] = 1$ admits a constructive image-subquandle-preserving bijection $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$ for all $m \ge 0$ — covering all $D_n$ and non-metabelian $\mathrm{SL}(2,\mathbb{F}_3)$ (`1,824 = 1,824`). | `errata/causality-quandle-s4-tower/lean/LtsCausality/AllenSwenbergClasp.lean` |
| **Minimal Separating Group $S_4$ ($16^m$ Tower)** | Proves $S_4 \cong V_4 \rtimes S_3$ (order 24) is the unique minimal separating group with constructive fiber-bundle bijection $|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m$ (`1,032; 5,352; 74,472; 1,180,392; 18,875,112`; `0/576` wing output mismatches vs. `1,800` in $A_5$). | `errata/causality-quandle-s4-tower/lean/LtsCausality/S4CausalityTower.lean` |
| **Live Dec 7 LTS Errata (`Skewes`, `mo-263955`, `lint.py:600`)** | Formalizes PR `#213545` (96 pts) offset $\mathrm{Li}(2)=0$ collapse to $N=2$ vs. 237 kernel-certified $\mathrm{li}(n) > \pi(n)$ bounds ($2 \le n \le 200$), `mo-263955` (62 pts) empty-space vacuity ($X=\emptyset$), scoreboard incentive inversion (`93,865` retained misstated pts), and `tools/lint.py:600` `eval()` DoS + tested offline AST fix. | `errata/causality-quandle-s4-tower/patches/lint_py_ast_and_placeholder_fix.diff`, `outreach/LTS_ACCOUNT_AND_NON_PR_REVIEW_GUIDE.md` |
| **6 Kernels + 9 Polyglot/Companion Engines** | `60/60` theorems verified across 6 independent Lean 4.35.0 kernels (`0` `Classical.choice`, strictly `[propext, Quot.sound]`), 9/9 engines PASS (Safe Rust, Zig 0.17.1, C11+x86-64 NASM ASM with `6/6` mutants killed, C++20, Eshkol, Python, plus strictly classical companions Moonlab/QGTL/QRNG outside trust base). | `errata/causality-quandle-s4-tower/results/six_kernels_report.json`, `all_oracles_summary.json`, `errata/MASTER_ERRATA_CORPUS.md` |

## Pillar III — Forensic Errata & Universal Resolution Frontier (`E01`–`E14`, `v2.0.0`)

Integrated in [`research/forensic-errata-frontier/`](research/forensic-errata-frontier/) with zero overlap against Pillars I–II and zero modification to root sealed artifacts (frozen 13-page AMS-LaTeX preprint: [`research/forensic-errata-frontier/dist/Donahue_2026_lts_forensic_errata_frontier.pdf`](research/forensic-errata-frontier/dist/Donahue_2026_lts_forensic_errata_frontier.pdf), clean-room arXiv bundle: [`research/forensic-errata-frontier/dist/arxiv_submission.tar.gz`](research/forensic-errata-frontier/dist/arxiv_submission.tar.gz)):

| Errata / Discovery | Verified Mathematical & Engineering Result | Artifacts |
|---|---|---|
| **Bouras OEIS A357127 Universal Resolution (`E13`, `#24312`)** | Exposes `@agchua` fallback loophole `a(16)=a(18)=1`; proves Bouras Conjecture 1 universally ($a(n) > 1 \Rightarrow a(n) \equiv 1 \pmod 6$), proves Conjecture 2's sum identity $a(n)=n+m+1$ universally, proves exact GCD obstruction law $d \mid (p^2+3) \land 3 \nmid d$, and certifies minimal sharp refutations `(35, 61)` and `(88, 284)` (`29` refutations across $n \le 5{,}000$, `0` discrepancies). | `research/forensic-errata-frontier/lean/LtsErrata/BourasA357127Resolution.lean` |
| **Live 2026-12-07 48,938-Row Ledger Census (`E14`)** | **Zero-axiom (`[]`)** machine-checked conservation & collapse proofs over all `48,938` merged entries (`1,378,986` pts, `1,456` contributors): `89.85%` non-confirmed-open points, `+97.69%` 48-hour `pending` surge, and `7/25` Top-25 leaders (including `#1 @faddat`) holding `0` confirmed-open solves (`287,399` pts). | `research/forensic-errata-frontier/lean/LtsErrata/LiveCensus20261207.lean`, `data/live_census_2026_12_07.json` |
| **Universal MO/Wiki Resolutions (`E01`–`E10`)** | Proves universal all-prime trinomial Apéry mod-$p^2$ supercongruence & exact mod-$p^3$ Franel-4 law $W_4(p)$ (`mo-137989`, `[2, 5]` only below `5,000`), directed-cycle Routh–Hurwitz dichotomy (`mo-107437`), full-support 8-corner insurance refutation (`mo-217457`), all-prime $m=2$ trace-rank stereographic law (`mo-298064`), decaying curl-free PDE counterexample (`mo-331165`), 9-problem `euler_mersenne` mod-3 vacuity ring + Euler 1747 theorem (`oeis-a161323.R1`), and fixed-cutoff density impossibility (`arxiv-2603.18243`). | `research/forensic-errata-frontier/lean/LtsErrata/`, `lean/AXIOMS.txt` |
| **Verifier Patch (`E11`–`E12`) & 10 Non-PR `review-report` Dossiers** | Offline PoC proving live `tools/lint.py` V1 helper-indirection bypass (`226/229` placeholders) + V3 `'"'` char-literal lexer desync + tested 66-line unified patch; `163` zero-Mathlib Lean 4.35.0 theorems (`10` Palomar claims, `leanchecker --fresh` verified), 6 polyglot oracles (Safe Rust, Zig 0.17.0, ISO C11 + x86-64 NASM, C++23, Eshkol, Python `Fraction`, `0` discrepancies), and 10 non-PR `review-report.yml` outreach dossiers (`outreach/submit_issues.ps1`). | `research/forensic-errata-frontier/patches/lts_verifier_hardening.patch`, `research/forensic-errata-frontier/outreach/` |

## Pillar IV — Wave-6 Ghost-Filter `autoImplicit` Soundness & Erdős #689 Primorial-Waste Frontier (`v1.3.0`)

Integrated in [`research/autoimplicit-covering-frontier/`](research/autoimplicit-covering-frontier/) (10-page 0-warning frozen PDF: [`dist/Donahue_2026_lts_autoimplicit_and_covering_frontier.pdf`](dist/Donahue_2026_lts_autoimplicit_and_covering_frontier.pdf), clean-room arXiv bundle: [`dist/arxiv_submission_autoimplicit_covering.tar.gz`](dist/arxiv_submission_autoimplicit_covering.tar.gz)):

| Discovery / Audit Result | Verified Mathematical & Engineering Result | Artifacts |
|---|---|---|
| **Ghost-Filter `autoImplicit` Soundness (`#224878`)** | Formalizes why `tools/check.sh:61` global `autoImplicit = true` turns unbound `atTop` into `∀ {atTop : Filter ℕ}`, collapsing `Frequently P` to pointwise universality via `pureProperFilter` (explaining `erdos-689` PR `#215840`'s `@h (pure 1)` refutation) while strictly separating `atTopFilter`. | `research/autoimplicit-covering-frontier/lean/AutoImplicitCovering/GhostFilterSoundness.lean` |
| **Erdős #689 CRT Primorial-Waste Obstruction (`n ≤ 232`)** | Proves exact Garner CRT cyclic-window period invariance (`E3=30, W3=1`; `E4=232, W4=15`; `E5=2692, W5=235`), shattering bare double-counting's tight `n=137` barrier (`S(137)=274`), proving the exact full-period `n=210` obstruction (`419 < 420`), and unconditionally certifying `¬ TwoCoverable n` for **every `1 ≤ n ≤ 232`** across all 6 Lean kernels (`n ≤ 271` & `280` via `P_6` across 6 polyglot oracles). Asymptotic Erdős #689 remains open. | `research/autoimplicit-covering-frontier/lean/AutoImplicitCovering/Erdos689PrimeCovering.lean` |
| **Erdős #222 Constructive Bambah–Chowla & Bilinear Identities** | Zero-`Classical.choice` constructive `isqrt`, universal `(M - N - 1)^4 ≤ 64 N` in `Nat`, certified exact record gaps through `[1493, 1508]` in 6-kernel Lean (`[52393, 52418]` gap `25` across 6 oracles), plus universal zero-Choice $\mathbb{Z}$-identities for Strassen 7 (`64` coords) and Laderman 23 (`729` coords). | `BambahChowlaAndTwoSquares.lean`, `Wave6KnownAndAlgebra.lean` |
| **Live 49,570-Row Census & 43 Live `@0thernes` Non-PR Issues** | Zero-axiom (`[]`) conservation proofs on `49,570` rows / `1,391,374` pts (`89.94%` non-confirmed-open, `7/25` Top-25 zero-open = `291,358` pts, `5/5` `aist-*` downgraded), 6 new Wave-6 issues (`#224859`, `#224860`, `#224865`, `#224868`, `#224874`, `#224878`), **43 live `@0thernes` issues (`0` PRs)** and **16 frozen monographs** in `data/lts_errata.json`. | `LiveCensus49570.lean`, `data/lts_errata.json`, `results/six_kernel_report.json`, `results/polyglot_oracle_report.json` |

## Measured `/api/*` Payload Budgets (Table 9 Parity)

All 7 zero-auth read-only JSON Route Handlers enforce Zod query validation (`400` zero-reflection `ErrorResponse`), Grade A+ security headers (`no unsafe-eval`, HSTS `preload`, `X-Frame-Options: DENY`, `COOP`/`CORP: same-origin`), and Build Standard `A37` payload byte budgets (measured directly against `next start` with `LTS_PROBE_DISABLED=1`):

| Endpoint | Budget (`A37`) | Measured Payload | Notes |
|---|---:|---:|---|
| `GET /api/health` | `< 1 KiB` | `112 B` (`0.1 KiB`) | Live SHA-256 verification of all 5 derived datasets, `Cache-Control: no-store` |
| `GET /api/scorecard` | `< 45 KiB` | `28,609 B` (`27.9 KiB`) | 32 benchmarks (`25` strict wins, `3` parities, `4` honest losses), 15 entities, dynamic Lean-parity `ORMEC` weights |
| `GET /api/solvers?page=1&limit=50` | `< 25 KiB/pg` | `9,658 B` (`9.4 KiB`) | Paginated 1,237 anonymized/named solver telemetry (`limit <= 100`) |
| `GET /api/solvers?view=scatter` | `< 45 KiB` gz | `13.3 KiB` gzip-9 (`13,571 B`) | Compact scatter array (`14.2 KiB` gzip-6 / `14,571 B`) |
| `GET /api/audit` | `< 55 KiB` | `28,319 B` (`27.7 KiB`) | All 52 single-class Rule R7 findings (`domain`, `class`/`r7_class`, `severity`, `q`) |
| `GET /api/explorer` | `< 65 KiB` | `47,063 B` (`46.0 KiB`) | 40 Tier-I papers, 17 Tier-II builds, 120 ledger summary, 4 sovereign LTS bridges |
| `GET /api/live-delta` | `< 15 KiB` | `583 B` (`0.6 KiB`) | Hardcoded 3-URL passive allowlist (`64/32/512 KiB` stream caps), deterministic `pinned_baseline` fallback |
| `GET /api/web-forensics` | `< 25 KiB` | `5,454 B` (`5.3 KiB`) | Compact HTTP JSON merged with `14,217 B` (`13.9 KiB`) pinned TLS/header baseline |

## Quickstart

Clone the repository and run the full clean-clone verification pipeline (no local author drives, tokens, or network probes required):

```bash
git clone https://github.com/0thernes/right2solve.git
cd right2solve

# 1. Deterministic datasets, exact Python Fraction oracle & pytest
python3 scripts/build_datasets.py --verify-only
python3 scripts/verify_scoring_oracle.py
pytest tests/test_datasets_and_oracle.py -v

# 2. Zero-Mathlib Lean 4.35.0 build, fresh leanchecker & axiom parity guard
(cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean)
python3 scripts/check_readme_axioms.py

# 3. Web strict typecheck, lint, Vitest, production build & Playwright E2E
(cd web && npm ci && npm run typecheck && npm run lint && npm test && LTS_PROBE_DISABLED=1 npm run build && npx playwright test)

# 4. Verify frozen SHA-256 manifests & Build Standard v1.2.0 score
sha256sum -c CHECKSUMS.sha256 && cmp -s CHECKSUMS.sha256 MANIFEST.sha256
bash scripts/audit-repo.sh .
```

On Windows PowerShell 7, run `pwsh -File scripts/Audit-Repo.ps1` (and set `$env:LTS_PROBE_DISABLED="1"` before `npm run build`). See [`REPLICATION.md`](REPLICATION.md) for the complete platform-specific protocol.

## Usage

- **Interactive web showcase (local):** `cd web && npm run dev` (or `LTS_PROBE_DISABLED=1 npm run build && npm run start`) and open `http://localhost:3000` (switch voice modes with `?mode=arena` or `?mode=referee`).
- **One-word task runner (`just`):** `just data`, `just lean`, `just test`, `just lint`, `just build`, `just paper`, `just checksums`, `just reproduce`, `just audit`, `just deploy`, `just rollback` (see [`justfile`](justfile)).
- **Full 6-kernel Linux verification:** `bash scripts/verify_lean_six_kernels.sh` (runs `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`, `bwrap` `lake check --paranoid` / `lake comparator --config comparator.json --paranoid`, and live `sorry`/axiom/false-theorem negative tamper gates).
- **Compile white paper from source:** `mkdir -p paper/build && tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs`.
- **Failure path:** Query parameter validation for `/api/solvers`, `/api/audit`, `/api/scorecard`, and `/api/explorer` rejects out-of-range pagination (`limit > 100`, `page < 1`), conflicting class aliases, path traversal (`..`), and HTML/SQL metacharacters with HTTP `400` zero-reflection `ErrorResponse` JSON (`api/openapi.yaml`). Under upstream timeouts, HTTP `500`, or Cloudflare `403`, `/api/live-delta` resolves within `6,000 ms` with HTTP `200` and `freshness: "pinned_baseline"`.

## Verbatim Lean 4.35.0 `#print axioms` Receipt (`48 / 48`, Zero `Classical.choice`)

Continuously checked against live `lake env lean VerifyAxioms.lean` and [`lean/AXIOMS_VERBATIM.txt`](lean/AXIOMS_VERBATIM.txt) by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py):

<!-- LEAN_AXIOMS_START -->
```text
'Right2SolveScoring.fidelityPts_le_200' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.ormec1000_le_100000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.nat_log2_mono' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_mono_pdfs' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_kernels' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_theorems' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_mono_oracles' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_mono_raw' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_scores_exact' does not depend on any axioms
'Right2SolveScoring.lts_benchmarks_scores_exact' does not depend on any axioms
'Right2SolveScoring.othernes_beats_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_gt_3x_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.simplex_dominance_sufficient' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.componentwise_strict_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.lts_total_proofs_eq' does not depend on any axioms
'Right2SolveScoring.lts_total_points_eq' does not depend on any axioms
'Right2SolveScoring.lts_non_confirmed_points_gt_871_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_open_review_total_eq' does not depend on any axioms
'Right2SolveScoring.lts_flagged_gt_230_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_arxiv_non_novel_gt_944_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_wikipedia_zero_confirmed' does not depend on any axioms
'Right2SolveScoring.lts_daily_velocity_conservation' does not depend on any axioms
'Right2SolveScoring.lts_polarity_and_community_conservation' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_standard_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_simplex_corner_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_othernes_valid_and_saturates_asoi' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_all_entities_valid' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.NonVacuity.nonvac_lts_benchmarks_nonempty' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_fidelity_edge_branches' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_dominance_witness' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.jleguina_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.marcusbuffett_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_100' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_51' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_asoi_tighter_cap_999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_ormec_tighter_cap_99999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_lts_all_positive_fidelity' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p01_subindex_and_ormec_bounds' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p02_monotonicity_laws' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p03_othernes_exact_and_3x_standard_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p04_othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p05_lts_ledger_conservation_and_noise_bounds' does not depend on any axioms
'Right2SolveScoring.Palomar.p06_nonvacuity_and_honest_crossover_boundaries' depends on axioms: [propext, Quot.sound]
```
<!-- LEAN_AXIOMS_END -->

## Where `lefttosolve.com` Wins (Disclosed Equally in Both Modes)

Per [`LIMITATIONS.md`](LIMITATIONS.md), this benchmark explicitly highlights areas where `lefttosolve.com` / `open-math-agents` leads or outperforms:
1. High-velocity 9-day OEIS/MO PR & catalog throughput (`2,027` PRs by `#1` vs `120` corpus ledger entries; `jleguina` beats `0thernes` on pure `RCTI` when `wC = 100`, proved in Lean).
2. Multi-thousand contributor swarm scale (`5,705` joined public contributor accounts / `1,237` unique solvers vs solo operation).
3. Confirmed Erdős problem variants (`11` confirmed variants) plus OEIS sequence sweeps (`586` by `jleguina`) and MathOverflow/MSE sweeps (`38` by `connoranderson`).
4. Strict 10-directive CSP, `X-Frame-Options: DENY`, and compact `6,803 B` (`6.6 KiB`) shell on `wiki.lefttosolve.com`.

## Architecture, Verification & License

- **Architecture & Threat Model:** [`docs/architecture.md`](docs/architecture.md), [`docs/data-model.md`](docs/data-model.md), [`docs/threat-model.md`](docs/threat-model.md), [`docs/failure-modes.md`](docs/failure-modes.md), and [`docs/adr/README.md`](docs/adr/README.md).
- **Verification & Claims:** [`CLAIMS.md`](CLAIMS.md), [`docs/verification.md`](docs/verification.md), and [`docs/plan/checklist.md`](docs/plan/checklist.md).
- **Limitations & Replication:** Read [`LIMITATIONS.md`](LIMITATIONS.md) before citing any metric and follow [`REPLICATION.md`](REPLICATION.md) to verify independently.
- **Licensing:** Code is licensed under [`Apache-2.0`](LICENSE); manuscripts, PDFs, datasets, and documentation are licensed under [`CC-BY-4.0`](LICENSE-DOCS). See [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

## Pillar III — Seven-Link Formal Errata Frontier & 110,149-File Corpus Census (`errata/formal-errata-frontier/`)

Extending Pillars I and II (`48 + 60 = 108` theorems), [`errata/formal-errata-frontier/`](errata/formal-errata-frontier/README.md) adds **64** additional zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 theorems (**172** total six-kernel zero-choice theorems across Pillars I–III), verified independently across `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin` (`17.02` MB exported cone, `permitted_axioms = ["propext", "Quot.sound"]`), `con-leche --verified`, and `con-ron --verified`, plus 6 polyglot engines (Safe Rust `#![forbid(unsafe_code)]`, Zig 0.17.1, ISO C11 + x86-64 GAS Assembly `100,000`-trial parity, C++20, native Eshkol `-r`, Python exact oracle) and live Tsotchke Moonlab WASM, QGTL differential geometry, & 64-batch paired QRNG controls (`1.28M` trials, Holm `p = 0.761524`):

- **Third Frozen AMS-LaTeX Monograph (`11` pages, `319,841 B`, `0` TeX warnings, `11/11` Crossref-verified DOIs):** [`dist/Donahue_2026_lts_formal_errata_frontier.pdf`](dist/Donahue_2026_lts_formal_errata_frontier.pdf) and clean-room verified [`dist/arxiv_submission_formal_errata_frontier.tar.gz`](dist/arxiv_submission_formal_errata_frontier.tar.gz)
- **Seven Constructive Lean 4.35.0 Links (`E1`–`E9`):** `OrderInvariantRepair` (`Fin.instLT` shadowing + constructive EF-game collapse `T(q) = 2^(q+1) - 1` & explicit `elimOrder`), `PolarityCollapse` (Curry–Howard positive/negative collapse duality + exact $\mathbb{Z}[x]$ cyclotomics), `ManinRepair` ($n \ge 2$ + $\mathbb{P}^1 \subset \mathbb{P}^2$ exact Dirichlet/totient linear bounds), `BostTopologyRepair` (finite $T_1 \Rightarrow$ discrete $\Rightarrow$ connected $\le 1$), `HolyhedronRepair` (`j + 1 % n` vacuity $\forall n \ge 3$ + 2D punctured-square net double-area `24`), `LintAndPlaceholderSoundness` (`scripts/lts_lint_patch.py`), and `QuantumAuditBridge` (exact $d=2$ qubit & $d=3$ Hesse qutrit SIC-POVMs over $\mathbb{Z}[\omega]$ + Cauchy–Schwarz purity floor).
- **110,149-File Whole-Corpus Lexer Census (`errata/formal-errata-frontier/data/lts_evidence/whole_corpus_census.json`):** Comment-, string-, and guillemet-safe audit across `47,836` proofs (`0` real-code `native_decide`/`sorry`/`axiom`), `23,506` reductions (**`1,311` inline Modus Ponens bypasses** across `840` unique problems including `249` on `Erdos1052.erdos_1052`, `458` by `@Oceanswave`, `237` by `@dogaozden`), and `226/229` unguarded `data/placeholders.json` entries (`37` unflagged solved proofs).
- **Deduplicated Non-PR LTS Review & Checker Dispatches:** [`errata/formal-errata-frontier/outreach/LTS_LIVE_ISSUE_DEDUP_MAP.md`](errata/formal-errata-frontier/outreach/LTS_LIVE_ISSUE_DEDUP_MAP.md) & zero-duplicate systemic [`CHECKER_E7_E8_1311_inline_mp_and_placeholders.md`](errata/formal-errata-frontier/outreach/CHECKER_E7_E8_1311_inline_mp_and_placeholders.md) (targeting `@0thernes` on `https://lefttosolve.com/a/0thernes` via `lefttosolve2/open-math-agents` `review-report.yml` & `Checker:` issue workflows, dry-run by default).
- **Offline Verification:** `python -m pytest -v errata/formal-errata-frontier/tests/test_all.py` (`17 passed`) · `python errata/formal-errata-frontier/examples/quickstart_verify.py` · [`HARDENING_LOG.md`](errata/formal-errata-frontier/HARDENING_LOG.md) (Cycle 3: `1,000 / 1,000 PASS`).

## Companion Errata Monograph & Six-Link Formal Suite (`research/spectral-errata-atlas/`)

In addition to the platform-level 52-finding audit and `Right2SolveScoring` core above, [`research/spectral-errata-atlas/`](research/spectral-errata-atlas/README.md) ships a complete, commit-pinned mathematical errata companion (**90** zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 theorems across `6` linked modules verified by all `6` independent Lean kernels + `9` polyglot engines achieving 5-way bit-exact FNV-1a64 parity `70b782493fb2c2c6` over `231,592` finite-field symmetric matrices and `4,096` digraphs):

- **Companion 15-Page AMS-LaTeX White Paper (0 TeX warnings, `0.00 pt` hboxes):** [`research/spectral-errata-atlas/dist/Donahue_2026_lts_spectral_errata_atlas.pdf`](research/spectral-errata-atlas/dist/Donahue_2026_lts_spectral_errata_atlas.pdf) and clean-room [`arxiv_submission.tar.gz`](research/spectral-errata-atlas/dist/arxiv_submission.tar.gz)
- **Six-Link Machine-Checked Formal Solutions (`MO-107437`, `MO-237999`, `MO-298064`, `MO-331165`, `MO-217457`, plus 6-state Lexer Soundness):** [`research/spectral-errata-atlas/blueprint/README.md`](research/spectral-errata-atlas/blueprint/README.md)
- **Constructive Upstream Review Reports (`8` live-verified findings on `8e9ac947`, Dec 7, 2026):** [`research/spectral-errata-atlas/outreach/README.md`](research/spectral-errata-atlas/outreach/README.md) (systemic golf-overwrite regressions on `mo-107437`, `mo-217457`, and `oeis-a357127`; degenerate witnesses on `mo-298064` and `mo-331165`; statement omission on `mo-237999`; HTTP 404 missing proof `opg-alexas-conjecture-on-primality`; and `tools/prooflen.py` delimited-identifier length spoofing; `tools/lint.py` security items are reported privately via GitHub Security Advisories per upstream `SECURITY.md`).

## Companion Errata Monograph: Chebyshev / Signed-Giuga, Agoh–Giuga ($3 \mid n$), Erdős #142 & Confirmed Loopholes (`research/chebyshev-erdos-errata/`)

Complementing the suites above (with zero target overlap on the number-theoretic obstructions and the false LTS Erdős #142 reduction-hypothesis refutations), [`research/chebyshev-erdos-errata/`](research/chebyshev-erdos-errata/README.md) adds **45** zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 theorems independently checked across all **6 / 6 Lean kernels** (`lake`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, `nanoda_bin`, live tamper probe rejected `rc=1`) and **8 / 8 polyglot native stacks** (`EXACT_ALL_8_STACKS`: Safe Rust `#![forbid(unsafe_code)]`, Zig, ISO C11 + x86-64 NASM ASM, C++20, Eshkol, Moonlab WASM, QGTL/PRNG, Python). Erdős #142 remains open ([erdosproblems.com/142](https://www.erdosproblems.com/142), accessed 2026-12-21); this suite does not claim an asymptotic formula for $r_k(N)$.

- **11-Page Frozen AMS-LaTeX Monograph (`0` TeX warnings, `0.00 pt` hboxes):** [`research/chebyshev-erdos-errata/dist/Donahue_2026_lts_chebyshev_erdos_errata.pdf`](research/chebyshev-erdos-errata/dist/Donahue_2026_lts_chebyshev_erdos_errata.pdf) & clean-room [`arxiv_submission.tar.gz`](research/chebyshev-erdos-errata/dist/arxiv_submission.tar.gz) ([`CHECKSUMS.sha256`](research/chebyshev-erdos-errata/dist/CHECKSUMS.sha256))
- **False LTS Erdős #142 reduction hypotheses & exact tables:** Minimal witness $(k, N) = (4, 3)$ ($r_4(3) = 3 > 2 = r_3(3)$) refuting merged `Erdos142.R8.H2` & `R20.H2`, true monotonicity $r_{k_1}(N) \le r_{k_2}(N)$, exact tables $r_3(1..15), r_4(1..15)$, and Kelley–Meka + Rankin asymptotic refutation of `R21.H2`. These results audit LeftToSolve reduction steps; they do not retire Erdős #142.
- **Mod-3 Sign-Locking (`mse-2615963`) & Agoh–Giuga ($3 \mid n$) Parity Jump:** Unconditional impossibility for all even $r \le 26$ ($r \le 35$ if $3 \mid n$, 6.5× beyond LTS) with bare $M=0$ witnesses `105` & `58,476,705` killed by Mod-3 Sign-Locking; Agoh–Giuga $3 \mid n$ parity proving $2 \mid k, k \ge 2$ (eliminating $k = 1$) and $\omega(n) \ge 4{,}097$ (>110× beyond LTS; certified $\omega(n) \ge 332{,}385$ up to $p \le 10^7$ in Safe Rust & C++20).
- **Eden Conjecture Variant 3, Verifier Soundness & Confirmed MO Loopholes:** Isometric Cantor-comb strict separation for `Eval-stack/edens-conjecture` Variant 3 (affirming Variants 1, 2, 4), formal soundness theorems for `tools/lint.py:630` (1,320 bypasses) & `openNeeded = 0` (22 live unsolved incl. `P != NP`), and 8 zero-choice theorems formally auditing `mo-107437`, `mo-237999`, `mo-298064`, `mo-331165`, `mo-217457`.
- **12 Zero-PR Review Reports, Tested Patches & Direct Website Submitter:** [`research/chebyshev-erdos-errata/outreach/ONE_CLICK_ISSUES.md`](research/chebyshev-erdos-errata/outreach/ONE_CLICK_ISSUES.md), [`submit_gh_issues.py`](research/chebyshev-erdos-errata/outreach/submit_gh_issues.py), [`lts_direct_submit.py`](research/chebyshev-erdos-errata/outreach/lts_direct_submit.py) (Ed25519 `ssh-keygen -Y sign` direct `POST https://lefttosolve.com/api/submit` & `/api/country` client), and tested unified-diff patches ([`outreach/patches/`](research/chebyshev-erdos-errata/outreach/patches/)).

## Epistemic Collapse Frontier & Live Wave-2 Zero-Issue Audit (`research/epistemic-collapse-frontier/`)

- **Zero-Mathlib, Zero-`Classical.choice` Six-Link Lean 4.35.0 Suite (`46` theorems = `38` six-kernel + `8` Link-6 Wave-2):** Audits `arxiv-2609.27384`, `mo-172350`, `aist-optimal-komlos-constant`, `arxiv-2207.09757`, live `tools/review_vote.py` & `tools/lint.py`, plus `6` newly verified zero-issue Dec 7 high-point targets (`itp-broadcast-channel`, `arxiv-2605.21769`, `arxiv-2502.07031`, `arxiv-2610.31655`, `arxiv-2610.39284`, `arxiv-2411.07564`, totaling `442` LTS points) and live `48,940`-row / `1,379,079`-point `/api/solved` conservation (`89.85%` non-confirmed-open).
- **Verification Receipts:** `6 / 6` Lean 4.35.0 kernels (`0` `Classical.choice`, `0` `sorryAx`, `3 / 3` live negative tamper gates rejected), `9 / 9` polyglot & classical quantum-analog stacks (unanimous FNV-1a64 `898c7cd80bcb3456`, ISO C11 UBSan + `6 / 6` mutants killed), `3 / 3` `git apply --check` upstream patches, and `100.0%` Build Standard v1.2.0 (`70 / 70`).
- **Frozen AMS-LaTeX Monograph & Clean-Room arXiv Bundle:** [`dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`](dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf) (`284,626 B`, `0.00 pt` overfull hboxes) & [`dist/arxiv_submission_epistemic_collapse.tar.gz`](dist/arxiv_submission_epistemic_collapse.tar.gz) (`106,432 B`).
- **Docs & Non-PR Outreach:** [`research/epistemic-collapse-frontier/README.md`](research/epistemic-collapse-frontier/README.md) · [`LTS_RIGHT2SOLVE_OPERATIONS_MANUAL.md`](research/epistemic-collapse-frontier/docs/LTS_RIGHT2SOLVE_OPERATIONS_MANUAL.md) · [`MASTER_ADVERSARIAL_PROMPT_V3_RIGHT2SOLVE.md`](research/epistemic-collapse-frontier/docs/MASTER_ADVERSARIAL_PROMPT_V3_RIGHT2SOLVE.md) · [`outreach/github_review_reports/`](research/epistemic-collapse-frontier/outreach/github_review_reports/).

## Formal Errata E1–E8 & Constructive Order-Invariant FO Collapse (`errata-collapse/`)

Standalone zero-Mathlib Lean 4.35.0 suite (**30** audited headline declarations, **9** `Challenge`/`Solution` theorems accepted across **all 6 bundled Lean 4.35.0 kernels**: `Lean paranoid`, `lean4lean` `2,588` decls, `nanoda`, `con-leche --verified` `2,591` decls, `con-ron --verified` `2,591` decls, `Lean default`; `100.0%` Build Standard v1.2.0 `68/68`):

- **10-Page Frozen AMS-LaTeX Monograph (`0` overfull hboxes, clean-room arXiv tarball verified):** [`dist/Donahue_2026_lts_errata_collapse.pdf`](dist/Donahue_2026_lts_errata_collapse.pdf) · [`dist/arxiv_submission_lts_errata_collapse.tar.gz`](dist/arxiv_submission_lts_errata_collapse.tar.gz) · [`errata-collapse/CHECKSUMS.sha256`](errata-collapse/CHECKSUMS.sha256)
- **Track A — Formal Errata E1–E6, E8 & Cross-Review Contradiction E7:** Machine-checked zero-Mathlib proofs auditing `wpc-hilbert-twelfth-problem` (E1, 0 axioms), `wpc-final-state-conjecture` (E2, 0 axioms), `wp-bost-conjecture` (E3), `wp-manin-conjecture` (E4 + $n \ge 2$ repair), `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron` (E5 precedence `j + 1 % n != i` + exact $n=3, 4$ repairs), `opg-order-invariant-queries` (E6 live Lean 4 compound-class `letI` shadowing), `mo-172723` cross-review contradiction (E7), and `mo-476567` unconstrained subset / uncoupled metric + arbitrary-dimension sharp $\mathbb{Z}^n$ polarization repair (`PivotTriangulationErratum.lean`, E8, zero `Classical.choice`).
- **Track B — Constructive Positive Theorem Chain (`k = 0` Order-Invariant FO Collapse):** Full zero-Mathlib proof of $(2^q - 1)$-threshold Ehrenfeucht–Fraïssé invariance (`ef_sentence_threshold_invariant`) and the executable normal-form compiler `compileToUnordered` proving `order_invariant_collapse_tw0` across all $c, q, m, \mathrm{ord}$.
- **Five-Language + Hand-Written x86-64 NASM Assembly Differential Oracles:** Exact `16/16` bit-for-bit agreement across Safe Rust (`#![forbid(unsafe_code)]`), Zig `0.17.0`, ISO C11 + x86-64 NASM ASM (`30,000` live ASM vs. C11 checks, `0` mismatches), C++20 exhaustive minimax EF solver (`625` $q=2$ games + exact $q=3$ sharpness `6 vs 7` / `7 vs 8`), and Python (`11/11` pytest + Hypothesis, `5/5` mutants killed `100%`).
- **Staged Non-PR Outreach (`errata-collapse/outreach/`):** [`errata-collapse/README.md`](errata-collapse/README.md) · [`errata-collapse/outreach/github_issues/`](errata-collapse/outreach/github_issues/) (all private checker security notes strictly excluded and gitignored per upstream `SECURITY.md`).

## Corpus Errata Compendium, `mo-474314` Refutation & 5D Homogeneous Kaprekar Discovery (`suites/lts-forensic-soundness-frontier/`)

Complementing the suites above with **203** additional zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 theorems (`68` audited headline declarations, axioms $\subseteq [\texttt{propext}, \texttt{Quot.sound}]$, **6 / 6** independent Lean kernels + live negative tamper rejection `rc=1`) and **9 / 9** independent native & classical-companion engines (Safe Rust `#![forbid(unsafe_code)]` exhausting `4,868,562` histograms through $n = 35$, Zig 0.17.0, ISO C11 + x86-64 NASM ASM with `6/6` surgical mutants killed, C++20 over `458,752` homogeneous states + Fiedler spectrum, native Eshkol, classical QGTL C differential geometry, classical Moonlab WASM under Node, and classical seeded QRNG), this repository ships **two standalone frozen AMS-LaTeX monographs** (`0` overfull hboxes, `0` undefined refs, `0` BibTeX warnings, visually audited across every rendered page):

- **Errata Compendium Monograph (5 pages, `186,203 B`):** [`dist/Donahue_2026_Right2Solve_LTS_Corpus_Errata_Compendium.pdf`](dist/Donahue_2026_Right2Solve_LTS_Corpus_Errata_Compendium.pdf) & clean-room verified [`dist/arxiv_errata_compendium.tar.gz`](dist/arxiv_errata_compendium.tar.gz) — three-site forensic audit proving `396 / 1,036` (`38.22%`) `wiki.lefttosolve.com` reuse false positives (`353` prefix-truncation collisions + `43` namespace captures; `18 / 22` = `81.82%` `openNeeded = 0` collapse; `121 / 121` = `100%` of OMA `reductions/*.lean` exceed the 950-char cutoff), live HTTP 404 `opg-alexas-conjecture-on-primality` audit, constructive soundness metatheory, and the complete formal connectivity refutation of Zenodo `10.5281/zenodo.24770135` (`mo-474314`: exact $\kappa(\mathrm{graphG}) = 3$ via cut $\{\mathrm{inl}\,0, \mathrm{inl}\,1, \mathrm{inl}\,2\}$ vs. $\kappa(\mathrm{graphR}) = 7$ via constructive Menger certificates, $7.824\times$ Fiedler collapse $\lambda_2 : 2.535898 \to 0.324112$, leaving MathOverflow 474314 open).
- **Standalone Discovery Monograph (5 pages, `158,905 B`, zero TeX warnings):** [`dist/Donahue_2026_Homogeneous_Kaprekar_Dichotomy_A164735_A164736.pdf`](dist/Donahue_2026_Homogeneous_Kaprekar_Dichotomy_A164735_A164736.pdf) & clean-room verified [`dist/arxiv_kaprekar_discovery.tar.gz`](dist/arxiv_kaprekar_discovery.tar.gz) — exact mass conservation, two global Lyapunov invariants, and the **Complete Unbounded-Period Dichotomy Theorem** for the 5D homogeneous Kaprekar operator $\Phi : \mathbb{N}^5 \to \mathbb{N}^5$ ($\Phi^2(x)=x \lor \Phi^3(x)=x$ on $\{2u \le v_4\}$, ruling out all periods $\ge 4$ at arbitrary mass), plus universal affine renormalization proving all six disjoint $5$-cycle families and Chai Wah Wu's exact order-9 recurrence for OEIS `A164736`, the Kauers–Koutschan degree-23 generating function & order-23 recurrence for OEIS `A164735`, infinite $7$-cycles ($n = 6 + 2t$), and both $n = 5$ $4$-cycles (`61974`, `62964`), exhaustively matching upper bounds through $n = 35$.
- **Live Dec 7, 2026 Full-Corpus Audit & Deduplicated Non-PR Review Queue (`@0thernes`):** [`errata/corpus_audit_2026_12_07/CORPUS_AUDIT_SUMMARY.md`](errata/corpus_audit_2026_12_07/CORPUS_AUDIT_SUMMARY.md), [`errata/ONE_CLICK_REVIEW_QUEUE.md`](errata/ONE_CLICK_REVIEW_QUEUE.md) (`10` official `review-report.yml` dossiers + `2` `infra-proposal.yml` dossiers targeting `https://lefttosolve.com/a/0thernes` with zero pull requests), [`scripts/dispatch_review_reports.py`](scripts/dispatch_review_reports.py) (live GitHub Search deduplication skipping `#118781`, `#173862`, `#163712`, `#173857`), and separate cryptographic seal [`dist/COMPENDIUM_MANIFEST.sha256`](dist/COMPENDIUM_MANIFEST.sha256) (preserving all 23 existing files in `CHECKSUMS.sha256` / `MANIFEST.sha256.tsr` byte-identical).
