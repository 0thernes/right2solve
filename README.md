# right2solve (`0thernes/right2solve`)

> **Independent scientific & forensic audit — not peer reviewed.** `0 / 2,000` Mega-Atlas grand problems retired; `0` Clay Millennium Prizes claimed. See [LIMITATIONS.md](LIMITATIONS.md) for full epistemic boundaries and where `lefttosolve.com` wins.

Entity-blind formal benchmarking platform, zero-Mathlib Lean 4.35.0 verification suite, passive web/SRE forensic counter-architecture, and 23-page Tectonic AMS-LaTeX monograph auditing `lefttosolve.com` (`open-math-agents`) against the `0thernes` multi-kernel research corpus.

- **Maintenance status:** `active-development` (pre-release `1.0.0`, Build Pipeline Phase `P7` — local verification, 6-kernel Lean proofs, Next.js 16 production build & Playwright E2E, 23-page frozen PDF/arXiv bundle, and SHA-256 + DigiCert RFC 3161 provenance complete; public GitHub release, live Vercel deployment & DNS cutover pending release).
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
| **Cryptographic Provenance** | Deterministic LF-only `CHECKSUMS.sha256` == `MANIFEST.sha256` (18 frozen artifacts) + DigiCert RFC 3161 TSA timestamp (`MANIFEST.sha256.tsr`) + informational GitHub Actions SLSA `attest-build-provenance@v2` | [`CHECKSUMS.sha256`](CHECKSUMS.sha256), [`MANIFEST.sha256`](MANIFEST.sha256), [`MANIFEST.sha256.tsr`](MANIFEST.sha256.tsr) |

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
