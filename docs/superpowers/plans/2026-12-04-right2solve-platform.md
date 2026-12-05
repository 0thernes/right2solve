# `right2solve.com` (`0thernes/right2solve`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build, formally verify, document, publish, and deploy `right2solve.com` (`0thernes/right2solve`) — a solo-operated cyber-crimson Next.js + Three.js + ECharts forensic benchmark platform, zero-Mathlib Lean 4.35.0 scoring-verification suite, Build Standard v1.2.0 / Build Pipeline Models v1.1.1 repository, and Tectonic AMS-LaTeX white paper registered in `0thernes-research-archive`.

**Architecture:** One unified monorepo (`web/`, `lean/`, `paper/`, `data/`, `scripts/`, `docs/`, `api/`) built around a single unified **2026-12-05 post-publication** baseline (`40` Tier-I papers, `34` live Zenodo DOIs, `57/57` SWHIDs, `120` active ledger results, `227,377+` public Lean 4.35.0 theorems) and **one entity-blind pure-integer/rational scoring formula (`Right2SolveScoring`)** proved end-to-end in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 with bit-exact parity in Python (`fractions.Fraction`) and TypeScript (`web/src/lib/scoring.ts`). The Next.js 16 App Router app deploys to Vercel (`Root Directory = web`) with zero accounts/DB, strict A+ HTTP security headers, hybrid lightweight live + pinned heavy snapshot passive polling, Dual-Voice switcher (`ARENA / BROLY MODE` ↔ `FIELDS / REFEREE MODE`), lazy-loaded Three.js 3D lattice, and 52 strictly unique single-class Rule R7 findings (`32` Math/Formal + `20` Cyber/SRE/Web).

**Tech Stack:** Next.js 16 (App Router), React 19, TypeScript (strict), Tailwind CSS v4 + custom `cyber-tokens.css`, Three.js (`@react-three/fiber`, `@react-three/drei`), Apache ECharts (`echarts`), Zod, KaTeX, Vitest, Playwright, Python 3.13 + pytest, Lean 4.35.0 (`leanchecker`, Palomar `comparator.json`), Tectonic AMS-LaTeX, Vercel CLI, GitHub CLI (`gh`).

**Spec:** [2026-12-04-right2solve-platform-design.md](file:///Z:/%5BVibe%20Coded%20(AI)%5D/ANTIGRAVITY/RIGHT%202%20SOLVE%20WEBSITE%20MOGGING/docs/superpowers/specs/2026-12-04-right2solve-platform-design.md)

## Global Constraints

- **Identity & Legal Hygiene (Playbook v1.3):** Author/copyright is strictly `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`, `https://github.com/0thernes`). Use `0thernes` strictly as research lab / GitHub brand handle; NEVER write `"0thernes LLC"` anywhere.
- **Licensing:** Dual open license — `Apache-2.0` for all code (`web/`, `lean/`, `scripts/`, `.github/`), `CC-BY-4.0` for manuscripts, PDFs, datasets, and docs (`paper/`, `dist/`, `docs/`, `data/`, `README.md`).
- **Build Standard Hard Rules `R1`–`R9`:** Commit and push straight to `main` (no branches, no PRs, no hooks, no branch protection, no required checks, no commit/tag signing, no PR templates, no Dependabot, no Copilot instructions). CI is strictly informational. Zero fabricated numbers (`R6`). Exactly ONE Rule R7 class per finding (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
- **Security & Secrets Hygiene:** NEVER echo, log, write to disk, or commit any user password or secret. Zero user accounts, zero DB, zero cookies, zero third-party analytics. Passive public HTTP GET/HEAD only against LTS (never calling `/api/desk/` or `/api/verdict`, zero weaponized exploit PoCs).
- **PowerShell Bracket Safety:** Workspace path contains `[Vibe Coded (AI)]`; ALWAYS use `-LiteralPath` in PowerShell file cmdlets and avoid `Start-Process -WorkingDirectory` on bracketed paths (use Python/Node subprocesses).
- **Lean 4.35.0 Trust Bar:** Zero Mathlib, `autoImplicit = false`, `relaxedAutoImplicit = false`, `module` headers in all Lean modules, zero `sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`@[extern]`/custom axioms in proof modules, `#print axioms` strictly within `[propext, Quot.sound]` (`0` `Classical.choice`).
- **API Payload Budgets (`A37`):** `/api/health < 1 KB`, `/api/scorecard < 45 KB`, `/api/solvers < 25 KB/page` (`?view=scatter < 45 KB` gzipped), `/api/audit < 55 KB`, `/api/explorer < 65 KB`, `/api/live-delta < 15 KB`, `/api/web-forensics < 25 KB`.
- **Epistemic Honesty:** Explicitly state `"Independent scientific & forensic audit — not peer reviewed"`, `0 / 2,000` Mega-Atlas grand problems retired, and display where LTS wins (raw 9-day OEIS/MO throughput, `5,705` contributors, `11` confirmed Erdős variants, `wiki.lefttosolve.com` strict CSP & clean UI) equally in BOTH voice modes.

## Review Focus

1. **Upstream LTS Timeout / `500` / Cloudflare Challenge / Truncated HTML on `/api/live-delta`:** Must resolve within `6,000 ms` returning HTTP `200`, valid Zod schema, `freshness: "pinned_baseline"`, and zero unhandled exceptions (pinned in Task 4 Vitest failure-injection tests).
2. **Adversarial / Out-of-Range Query Params on `/api/audit` & `/api/solvers`:** Invalid enums, path-traversal strings, negative pages, or `limit > 100` must return HTTP `400` JSON error with zero unescaped reflection and bounded memory (pinned in Task 4 negative API tests).
3. **Boundary & Degenerate Weights in ORMEC Simulator (`wC ∈ {0, 50, 100}`, non-summing inputs):** Must normalize deterministically to sum `100` in exact integer arithmetic matching Lean `ormec1000` with zero `NaN` or float drift (pinned in Task 4 property & differential tests).
4. **WebGL Disabled / `prefers-reduced-motion: reduce` / `375px` Mobile Viewport:** Must gracefully fall back to the 2D SVG Verification Lattice with zero console errors, zero CSP violations, and zero horizontal overflow (pinned in Task 6 Playwright tests).
5. **Dual-Voice Mode Parity (`?mode=arena` vs `?mode=referee`):** Toggling voice mode or deep-linking must switch copy registers while keeping every verified KPI figure, Lean axiom block, DOI, SWHID, and honest-loss cell byte-identical (pinned in Task 6 Playwright parity test).

---

## File Structure Map

- **Repo & Standards Root:** `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `LICENSE`, `LICENSE-DOCS`, `THIRD_PARTY_NOTICES.md`, `CITATION.cff`, `.zenodo.json`, `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `SUPPORT.md`, `LIMITATIONS.md`, `REPLICATION.md`, `ROADMAP.md`, `CHANGELOG.md`, `VERSION`, `.gitignore`, `.gitattributes`, `.editorconfig`, `.gitleaks.toml`, `.env.example`, `justfile`, `repo-standard.schema.json`, `repo.yaml`, `CLAIMS.md`, `README.md`, `CHECKSUMS.sha256`, `MANIFEST.sha256`, `api/openapi.yaml`
- **Pipeline Docs (`docs/`):** `docs/plan/{00-idea,00-redteam,kill-criteria,02-requirements,02-metrics,slices,checklist}.md`, `docs/{architecture,data-model,threat-model,cost-model,failure-modes,stack-matrix,deploy,runbook,verification}.md`, `docs/adr/{README,0001-runtime-and-stack,0002-styling-architecture,0003-entity-blind-lean-scoring,0004-hybrid-live-polling}.md`
- **Data & Scripts (`data/`, `scripts/`, `tests/`):** `scripts/capture_web_forensics.py`, `scripts/build_datasets.py`, `scripts/verify_scoring_oracle.py`, `scripts/generate_paper_figures.py`, `scripts/check_readme_axioms.py`, `scripts/verify_lean_six_kernels.sh`, `scripts/Audit-Repo.ps1`, `data/{scorecard,solvers,audit,explorer,web_forensics_baseline}.json`, `data/MANIFEST.sha256`, `data/RAW_EVIDENCE_MANIFEST.sha256`, `tests/test_datasets_and_oracle.py`
- **Lean 4.35.0 (`lean/`):** `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `formalization.yaml`, `STATEMENT_FIDELITY.md`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `Right2SolveScoring/{Definitions,Dominance,LedgerConservation,NonVacuity,AdversarialTests}.lean`
- **Web Platform (`web/`):** Next.js 16 App Router (`next.config.ts`, `tsconfig.json`, `package.json`, `vitest.config.ts`, `playwright.config.ts`), `src/lib/{scoring,schemas,voice,live-poller,data-loader}.ts`, `src/app/api/{health,scorecard,solvers,audit,explorer,live-delta,web-forensics}/route.ts`, `src/components/{three,charts,hud,audit,math}/*`, `src/app/{page,scorecard/page,audit/page,explorer/page,forensics/page,paper/page,verify/page,robots,sitemap}.ts(x)`, `public/{.well-known/security.txt,llms.txt,llms-full.txt,openapi.json,paper/Donahue_2026_right2solve_forensic_audit.pdf}`, `tests/{scoring.test.ts,api.test.ts,e2e.spec.ts}`
- **White Paper (`paper/`, `dist/`):** `paper/main.tex`, `paper/references.bib`, `paper/figures/*.pdf|png`, `dist/Donahue_2026_right2solve_forensic_audit.pdf`, `dist/arxiv_submission.tar.gz`
- **CI:** `.github/workflows/ci.yml`

---

### Task 1: Repository Initialization, Build Standard v1.2.0 & Build Pipeline Models v1.1.1 Core

**Files:**
- Create: `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `LICENSE`, `LICENSE-DOCS`, `THIRD_PARTY_NOTICES.md`, `CITATION.cff`, `.zenodo.json`, `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `SUPPORT.md`, `LIMITATIONS.md`, `REPLICATION.md`, `ROADMAP.md`, `CHANGELOG.md`, `VERSION`, `.gitignore`, `.gitattributes`, `.editorconfig`, `.gitleaks.toml`, `.env.example`, `justfile`, `repo-standard.schema.json`, `repo.yaml`, `CLAIMS.md`, `README.md`, `api/openapi.yaml`, `scripts/Audit-Repo.ps1`
- Create: `docs/plan/{00-idea,00-redteam,kill-criteria,02-requirements,02-metrics,slices,checklist}.md`, `docs/{architecture,data-model,threat-model,cost-model,failure-modes,stack-matrix,deploy,runbook,verification}.md`, `docs/adr/{README,0001-runtime-and-stack,0002-styling-architecture,0003-entity-blind-lean-scoring,0004-hybrid-live-polling}.md`

**Interfaces:**
- Produces: Git repo on branch `main`, valid `repo.yaml` conforming to `repo-standard.schema.json`, `api/openapi.yaml` defining all 7 `/api/*` endpoints, `VERSION` (`1.0.0`) as single version source, `CLAIMS.md` seeded with planned claims `C01..C12`, patched `scripts/Audit-Repo.ps1` using `Join-Path $Root $f`.

- [ ] **Step 1: Initialize Git repo on `main` and copy/patch `repo-standard.schema.json` + `scripts/Audit-Repo.ps1` from `I:\All GH Repos\Repo Checklist\`**
  - Verify `git init -b main` succeeds in workspace; copy `repo-standard.schema.json` from `I:\All GH Repos\Repo Checklist\build-standard\repo-standard.schema.json`; copy `Audit-Repo.ps1` from `I:\All GH Repos\Repo Checklist\repo-template\scripts\` and patch `Test-TextFile` to resolve relative paths via `Join-Path $Root $f`.
- [ ] **Step 2: Create Build Standard v1.2.0 minimum-core & governance files**
  - Write `VERSION` (`1.0.0`), `LICENSE` (`Apache-2.0`, copyright `2026 Alexander Stephen Donahue`), `LICENSE-DOCS` (`CC-BY-4.0`), `THIRD_PARTY_NOTICES.md`, `CITATION.cff` (ORCID `0009-0006-8168-9648`, affiliation `Independent Researcher, Spokane, WA, USA`), `.zenodo.json`, `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `SUPPORT.md`, `LIMITATIONS.md`, `REPLICATION.md`, `ROADMAP.md`, `CHANGELOG.md`, `.gitignore` (excluding `node_modules`, `.next`, `.lake`, `paper/build`, `.env*` except `.env.example`, raw >5MB dumps), `.gitattributes`, `.editorconfig`, `.gitleaks.toml`, `.env.example`, `justfile` (`setup`, `data`, `lean`, `test`, `build`, `paper`, `audit`, `deploy`, `rollback`), `AGENTS.md`, `CLAUDE.md` (`@AGENTS.md`), `GEMINI.md` (`@./AGENTS.md`), `.cursor/rules/build-standard.mdc`, `CLAIMS.md`, `README.md`, and `repo.yaml` (strictly conforming to `repo-standard.schema.json` `additionalProperties: false` top-level keys).
- [ ] **Step 3: Create Build Pipeline Models v1.1.1 artifacts (`docs/plan/*`, `docs/*.md`, `docs/adr/*`, `api/openapi.yaml`)**
  - Write concise, high-signal, zero-filler `docs/plan/*`, C4 Mermaid `docs/architecture.md`, `docs/data-model.md`, STRIDE/OWASP `docs/threat-model.md`, `docs/cost-model.md` (Vercel Hobby/Pro + Squarespace domain unit costs), `docs/failure-modes.md`, weighted `docs/stack-matrix.md` (including Node vs Bun evaluation), `docs/deploy.md`, `docs/runbook.md`, `docs/verification.md`, ADRs `0001..0004`, and `api/openapi.yaml` covering `/api/health`, `/api/scorecard`, `/api/solvers`, `/api/audit`, `/api/explorer`, `/api/live-delta`, `/api/web-forensics`.
- [ ] **Step 4: Validate `repo.yaml` against `repo-standard.schema.json` and run `Audit-Repo.ps1`**
  - Run: `C:\Users\Alexa\.local\bin\python3.13.exe -c "import yaml, json, jsonschema; ..."` (or schema validator script) and `pwsh -File scripts/Audit-Repo.ps1`
  - Expected: `repo.yaml` schema valid (`0` errors), zero `"0thernes LLC"` hits, zero secrets.
- [ ] **Step 5: Commit Task 1 straight to `main`**
  - Run: `git add -A && git commit -m "chore: initialize Build Standard v1.2.0 & Build Pipeline Models v1.1.1 foundation"`

---

### Task 2: Deterministic Forensic Data Pipeline, Passive Web Capture & Exact Python Oracle

**Files:**
- Create: `scripts/capture_web_forensics.py`
- Create: `scripts/build_datasets.py`
- Create: `scripts/verify_scoring_oracle.py`
- Create: `data/scorecard.json`, `data/solvers.json`, `data/audit.json`, `data/explorer.json`, `data/web_forensics_baseline.json`, `data/MANIFEST.sha256`, `data/RAW_EVIDENCE_MANIFEST.sha256`
- Test: `tests/test_datasets_and_oracle.py`

**Interfaces:**
- Produces:
  - `EntityMetrics` record fields (exact canonical names shared with Lean & TS): `id`, `name`, `role`, `frozen_pdfs`, `dois`, `swhids`, `has_orcid`, `confirmed_research`, `reviewed_total`, `flagged_bogus`, `independent_kernels`, `zero_mathlib_pct`, `choice_free_pct`, `proved_theorems`, `has_palomar_tamper`, `has_nonvacuity_adversarial`, `zero_native_custom_ax`, `auto_implicit_false`, `oracle_languages`, `has_slsa`, `has_rfc3161`, `has_ots`, `fair4rs_passed`, `has_claims_ledger`, `has_prereg_limits`, `raw_catalog_proofs`, `confirmed_oeis_forum`, `nine_day_prs`.
  - `compute_entity_scores(m: EntityMetrics) -> ScoreBreakdown` returning exact integer tenths `(asoi, fvtai, rsei, rcti)` in `0..1000` and `ormec1000(scores, wA, wF, wR, wC)` in `0..100000` using integer floor division (`//`) and `int.bit_length() - 1` (exact `Nat.log2`) — identical to Lean 4.35.0.
  - `data/scorecard.json`, `data/solvers.json`, `data/audit.json`, `data/explorer.json`, `data/web_forensics_baseline.json` + `data/MANIFEST.sha256`.
  - CLI modes: `python scripts/build_datasets.py --build` (local raw→derived) and `python scripts/build_datasets.py --verify-only` (clean-clone/CI verification).

- [ ] **Step 1: Write failing tests in `tests/test_datasets_and_oracle.py`**
  - Tests assert:
    - `test_entity_blind_bounds_and_dominance`: all 15 entities score in `[0, 1000]` on `ASOI`, `FVTAI`, `RSEI`, `RCTI`; `0thernes` strictly beats every LTS leader at `(30, 30, 25, 15)` AND across all integer simplex points `(wA, wF, wR, wC)` with `wA+wF+wR+wC == 100` and `wC <= 50` (exhaustive check over all simplex combinations!).
    - `test_lts_ledger_conservation`: `pending + known + open + misstated + step + warmup == 35558` proofs and `371102 + 284812 + 122251 + 93682 + 82100 + 193 == 954140` points; non-confirmed points share `> 87.1%`.
    - `test_audit_52_unique_single_class`: exactly `52` findings (`32` `math_formal` + `20` `cyber_web`), `0` duplicate IDs/titles, every finding has exactly one valid Rule R7 class, all 10 classes populated in BOTH domains.
    - `test_payload_budgets_and_manifest`: `scorecard.json < 45 KB`, `audit.json < 55 KB`, `explorer.json < 65 KB`, `web_forensics_baseline.json < 18 KB`, `solvers.json` has exact `1237` rows (`Top-25 + Research Top-10` named verbatim, `#26..#1237` anonymized `solver_#NNNN`), gzipped `solvers.json < 35 KB`, `data/MANIFEST.sha256` matches every file byte-for-byte.
    - `test_verify_only_clean_clone_mode`: `scripts/build_datasets.py --verify-only` exits `0` without reading `Z:\` or `C:\Users\Alexa\.gemini\`.
- [ ] **Step 2: Run `pytest tests/test_datasets_and_oracle.py -v` to confirm initial failure**
  - Expected: FAIL (`ModuleNotFoundError` / missing `data/*.json`).
- [ ] **Step 3: Implement `scripts/capture_web_forensics.py`, `scripts/verify_scoring_oracle.py`, and `scripts/build_datasets.py`**
  - `capture_web_forensics.py`: passive GET/HEAD + Python `ssl` TLS inspection of `lefttosolve.com` (`/`, `/countries`, `/physics`, `/papers`, `/contributors`, `/robots.txt`, `/sitemap.xml`, `/.well-known/security.txt`, `/api/stats`) and `wiki.lefttosolve.com` (`/`, `/api/info`) writing `data/web_forensics_baseline.json` with UTC timestamp, exact bytes, TTFB ms, TLS cipher, and security-header matrix.
  - `verify_scoring_oracle.py`: implements `compute_entity_scores`, `ormec1000`, exhaustive simplex dominance verifier (checking every integer `(wA, wF, wR, wC)` with `wC <= 50`!), and `fractions.Fraction` exact cross-check.
  - `build_datasets.py`: compiles all 5 datasets from `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\0thernes-research-archive\registry\{PAPERS,BUILD_PAPERS,RESULTS_LEDGER}.json` + prior chat raw evidence (`lts_api_solved.json`, `oma_open_review.json`, `oma_community_review.json`, `all_rankings_computed.json`) + `web_forensics_baseline.json`, writes `data/MANIFEST.sha256` & `data/RAW_EVIDENCE_MANIFEST.sha256`, and implements `--verify-only`.
- [ ] **Step 4: Run capture, build, oracle, and pytest**
  - Run: `python3.13 scripts/capture_web_forensics.py && python3.13 scripts/build_datasets.py --build && python3.13 scripts/verify_scoring_oracle.py && python3.13 -m pytest tests/test_datasets_and_oracle.py -v`
  - Expected: All tests PASS (`0` failures), all byte budgets met, exhaustive simplex verification prints `PASS`.
- [ ] **Step 5: Commit Task 2 straight to `main`**
  - Run: `git add scripts/ data/ tests/test_datasets_and_oracle.py && git commit -m "feat(data): build deterministic Dec 5 forensic datasets, passive web capture, and exact Python oracle"`

---

### Task 3: Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Formalization (`lean/`)

**Files:**
- Create: `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/comparator.json`, `lean/formalization.yaml`, `lean/STATEMENT_FIDELITY.md`
- Create: `lean/Right2SolveScoring/Definitions.lean`, `lean/Right2SolveScoring/Dominance.lean`, `lean/Right2SolveScoring/LedgerConservation.lean`, `lean/Right2SolveScoring/NonVacuity.lean`, `lean/Right2SolveScoring/AdversarialTests.lean`
- Create: `lean/Challenge.lean`, `lean/Solution.lean`, `lean/VerifyAxioms.lean`
- Create: `scripts/verify_lean_six_kernels.sh`, `scripts/check_readme_axioms.py`

**Interfaces:**
- Consumes: Exact entity raw integer counts & computed tenths from `data/scorecard.json` (Task 2).
- Produces: Zero-Mathlib Lean 4.35.0 library `Right2SolveScoring` proving:
  - `asoi_le_1000`, `fvtai_le_1000`, `rsei_le_1000`, `rcti_le_1000`, `ormec1000_le_100000` (universal boundedness for ALL `EntityMetrics` and ALL weights summing to `100`)
  - `asoi_mono_*`, `fvtai_mono_*`, `rsei_mono_*`, `rcti_mono_*` (monotonicity)
  - `othernes_beats_all_standard` (exact dominance at `(30, 30, 25, 15)` over all 14 benchmark LTS leaders)
  - `othernes_dominates_simplex_le50 : ∀ wA wF wR wC, wA + wF + wR + wC = 100 → wC ≤ 50 → ∀ e ∈ ltsBenchmarks, ormec1000 e wA wF wR wC < ormec1000 othernesMetrics wA wF wR wC` (algebraic linear-programming / vertex-dominance proof over ALL natural-number weights with `wC ≤ 50`, zero floating-point!)
  - `lts_total_proofs_eq`, `lts_total_points_eq`, `lts_non_confirmed_points_gt_871_per_mille`, `lts_arxiv_non_novel_gt_944_per_mille`, `lts_wikipedia_zero_confirmed` (exact LTS ledger conservation & noise bounds)
  - `NonVacuity` witnesses + `AdversarialTests` proving weakened threshold (`wC = 100`, where `jleguina` beats `0thernes` on pure `RCTI`!) is constructively refutable (honest boundary theorem!).
  - Verbatim `#print axioms` output strictly within `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorryAx`, zero `_native`).

- [ ] **Step 1: Scaffold `lean/` project pinned to `leanprover/lean4:v4.35.0` with `autoImplicit = false` & `relaxedAutoImplicit = false`**
  - Create `lean-toolchain`, `lakefile.toml`, `comparator.json` (`permitted_axioms: ["propext", "Quot.sound"]`), `formalization.yaml` (Palomar v0.4 compliant: `relationship: other`, `theorem_names`).
- [ ] **Step 2: Author `Definitions.lean`, `Dominance.lean`, `LedgerConservation.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`**
  - Every `.lean` file begins with `module` header (Palomar compliance); keep `Challenge.lean` ≤ 200 lines & excluded from default build targets; prove `othernes_dominates_simplex_le50` algebraically via exact component inequalities (so `omega` / linear arithmetic closes it cleanly with ZERO `Classical.choice`!).
  - Include `AdversarialTests.lean` theorem `jleguina_beats_othernes_at_pure_rcti` (`wC = 100`) proving our honest-loss boundary is itself kernel-checked!
- [ ] **Step 3: Build cleanly, replay with `leanchecker --fresh`, capture verbatim `#print axioms`, and run live negative tamper test**
  - Run inside `lean/`: `lake build --wfail`, `lake env leanchecker --fresh Right2SolveScoring`, `lake env lean VerifyAxioms.lean`
  - Run negative tamper test: inject temporary `sorry` into a copy and verify `lean` / axiom check exits non-zero; remove temp copy.
  - Expected: `0` warnings, `0` errors, `leanchecker` exits `0`, every exported theorem shows `does not depend on any axioms` or strictly `[propext, Quot.sound]` (zero `Classical.choice`!).
- [ ] **Step 4: Write `lean/STATEMENT_FIDELITY.md`, `scripts/verify_lean_six_kernels.sh`, `scripts/check_readme_axioms.py`, and cross-verify Lean values against `scripts/verify_scoring_oracle.py`**
  - Add a Python test checking that every constant in `Definitions.lean` matches `data/scorecard.json` verbatim (`0` drift!).
- [ ] **Step 5: Commit Task 3 straight to `main`**
  - Run: `git add lean/ scripts/verify_lean_six_kernels.sh scripts/check_readme_axioms.py tests/ && git commit -m "feat(lean): add zero-Mathlib zero-Classical.choice Lean 4.35.0 formal proofs of entity-blind ORMEC dominance and LTS ledger conservation"`

---

### Task 4: Next.js 16 Web Core, Strict TS Scoring Engine, Hardened Security Headers & Backend APIs (`web/`)

**Files:**
- Create: `web/package.json`, `web/tsconfig.json`, `web/next.config.ts`, `web/postcss.config.mjs`, `web/vitest.config.ts`, `web/playwright.config.ts`
- Create: `web/src/lib/scoring.ts`, `web/src/lib/schemas.ts`, `web/src/lib/voice.ts`, `web/src/lib/live-poller.ts`, `web/src/lib/data-loader.ts`
- Create: `web/src/app/api/{health,scorecard,solvers,audit,explorer,live-delta,web-forensics}/route.ts`
- Create: `web/public/.well-known/security.txt`, `web/public/llms.txt`, `web/public/llms-full.txt`, `web/public/openapi.json`
- Create: `web/src/app/robots.ts`, `web/src/app/sitemap.ts`
- Test: `web/tests/scoring.test.ts`, `web/tests/api.test.ts`

**Interfaces:**
- Consumes: `data/*.json` copied/synced into `web/src/data/` by `scripts/build_datasets.py`.
- Produces:
  - `computeEntityScores(m: EntityMetrics): ScoreBreakdown` & `computeOrmec1000(s: ScoreBreakdown, w: WeightVector): number` & `normalizeWeights(raw: WeightVector): WeightVector` in `web/src/lib/scoring.ts` (bit-exact integer parity with Lean 4.35.0 & Python!).
  - `VoiceMode = "arena" | "referee"` & `VOICE_COPY` in `web/src/lib/voice.ts`.
  - `pollLiveDelta(fetcher?: typeof fetch): Promise<LiveDeltaResponse>` & `pollWebForensics(fetcher?: typeof fetch): Promise<WebForensicsResponse>` with injectable `fetcher` for failure-injection testing (`B21`).
  - All 7 Next.js Route Handlers with strict Zod query validation (`400` on invalid input), hardened response headers, and CDN cache directives.

- [ ] **Step 1: Scaffold `web/` package with pinned dependencies (`next`, `react`, `react-dom`, `zod`, `three`, `@types/three`, `@react-three/fiber`, `@react-three/drei`, `echarts`, `katex`, `@types/katex`, `lucide-react`, `tailwindcss`, `@tailwindcss/postcss`, `vitest`, `@playwright/test`, `typescript`, `eslint`, `eslint-config-next`)**
  - Configure `tsconfig.json` with `strict: true`, `noUncheckedIndexedAccess: true`, `exactOptionalPropertyTypes: true`.
  - Configure `next.config.ts` with all A+ security headers (`Strict-Transport-Security` preload, strict `Content-Security-Policy` with zero `unsafe-eval`, `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `Referrer-Policy`, `Permissions-Policy`, `COOP: same-origin`, `CORP: same-origin`, `X-DNS-Prefetch-Control: off`).
- [ ] **Step 2: Write failing Vitest tests in `web/tests/scoring.test.ts` and `web/tests/api.test.ts`**
  - `scoring.test.ts`:
    - Exact differential parity against every entity's Lean/Python scores in `data/scorecard.json`.
    - Property tests over 500 random valid weight vectors + boundary weights (`wC = 0, 50, 100`) confirming `0thernes > max(LTS)` for all `wC <= 50`, `jleguina > 0thernes` at `wC = 100`, `normalizeWeights` always sums to `100` with zero `NaN`.
  - `api.test.ts`:
    - Contract + byte-budget tests for `/api/health`, `/api/scorecard`, `/api/solvers`, `/api/audit`, `/api/explorer`.
    - **Review Focus #1 (Failure Injection):** Mocked fetcher throwing `AbortError` timeout, HTTP `500`, HTTP `403` Cloudflare HTML, and malformed body against `pollLiveDelta` → asserts HTTP `200`, valid Zod parse, `freshness === "pinned_baseline"`, zero throws.
    - **Review Focus #2 (Adversarial Query Params):** `/api/audit?class=../../etc/passwd&domain=DROP`, `/api/solvers?page=-5&limit=999999` → asserts HTTP `400` Zod error JSON, zero raw input reflection.
- [ ] **Step 3: Run `npm test` inside `web/` to confirm initial failure**
  - Expected: FAIL (`Cannot find module`).
- [ ] **Step 4: Implement `web/src/lib/*`, all 7 `/api/*` routes, `robots.ts`, `sitemap.ts`, and `web/public/*` security/agent files**
  - Ensure `next.config.ts` CSP allows Next.js hydration & WebGL/ECharts cleanly with ZERO console violations (verify during Task 6 Playwright!).
- [ ] **Step 5: Run Vitest + TypeScript `tsc --noEmit`**
  - Run inside `web/`: `npx tsc --noEmit && npm test`
  - Expected: `0` TS errors, 100% Vitest PASS.
- [ ] **Step 6: Commit Task 4 straight to `main`**
  - Run: `git add web/ && git commit -m "feat(web): add Next.js 16 core, Lean-parity TS scoring engine, hardened security headers, and 7 API endpoints"`

---

### Task 5: Cyber-Crimson Design System, Three.js 3D Verification Lattice & ECharts Interactive Suite

**Files:**
- Create: `web/src/app/globals.css`, `web/src/app/layout.tsx`
- Create: `web/src/components/hud/{VoiceContext,TopBar,LiveDeltaTicker,Footer,SectionFrame,KpiStrip,HonestBoundaryBanner}.tsx`
- Create: `web/src/components/three/{VerificationLatticeCanvas,VerificationLatticeScene,LatticeFallbackSvg}.tsx`
- Create: `web/src/components/charts/{OrmecSimulator,SolverScatterChart,PointInflationWaterfall,DailyVelocityChart,BenchmarksMatrix}.tsx`
- Create: `web/src/components/audit/{RuleR7WarRoom,SecurityHeaderDiffTable}.tsx`
- Create: `web/src/components/math/{KaTeXFormula,AxiomReceiptBlock,CitationCopyBox}.tsx`

**Interfaces:**
- Consumes: `scoring.ts`, `voice.ts`, `schemas.ts`, `data-loader.ts` (Task 4).
- Produces: Modular, WCAG AA+ accessible, responsive dark-obsidian (`#050507`) & Broly blood-crimson (`#DC143C`/`#FF1E38`) component library supporting global `ARENA / BROLY MODE` ↔ `FIELDS / REFEREE MODE` toggling, lazy-loaded WebGL 3D lattice with automatic `prefers-reduced-motion` / WebGL-absent SVG fallback, and interactive ECharts charts.

- [ ] **Step 1: Build `globals.css` (Tailwind v4 + `cyber-tokens.css` obsidian/crimson tokens, specular HUD frames, tabular nums, reduced-motion media rules, WCAG focus rings) and `layout.tsx` (self-hosted `Space Grotesk`, `Inter`, `JetBrains Mono`, self-hosted KaTeX CSS, global `VoiceProvider`, `TopBar`, `LiveDeltaTicker`, `Footer`, Schema.org `WebApplication` + `Person` ORCID JSON-LD)**
- [ ] **Step 2: Build the Three.js 3D Verification Lattice (`VerificationLatticeCanvas.tsx` + `VerificationLatticeScene.tsx` + `LatticeFallbackSvg.tsx`)**
  - Dynamic import (`ssr: false`), WebGL availability probe, `prefers-reduced-motion` check, `IntersectionObserver` pause, `dpr={[1, 1.75]}`.
  - Renders the crystalline crimson-gold 6-kernel `0thernes` icosahedral fortress (clickable nodes for flagship papers/DOIs) surrounded by the proportioned `lefttosolve.com` debris swarm (`38.9%` amber pending, `29.9%` gray known, `9.8%` pulsing hazard-crimson misstated, `8.6%` fragmented steps, `12.8%` tiny confirmed core) with interactive camera presets (`FORTRESS VS SWARM`, `6-KERNEL SHELLS`, `SIGNAL DECAY`).
- [ ] **Step 3: Build interactive ECharts, Audit, and Math components**
  - `OrmecSimulator.tsx`: 4 linked sliders (`ASOI`, `FVTAI`, `RSEI`, `RCTI`) calling `normalizeWeights` + `computeOrmec1000`, updating live ranked horizontal bar chart + radar chart, displaying the live Lean 4.35.0 simplex theorem badge (`wC ≤ 50% -> KERNEL-PROVED 0THERNES DOMINANCE` vs `wC > 50% -> HONEST SPEED-DOMINATED REGIME`).
  - `SolverScatterChart.tsx`: interactive log-scale scatter across all `1,237` solvers (Official Points vs Confirmed Research/Non-OEIS, bubble size = Flagged Defect Rate) + searchable/sortable paginated table (`GET /api/solvers`).
  - `PointInflationWaterfall.tsx` & `DailyVelocityChart.tsx`: `954,140` pts breakdown & Nov 26–Dec 4 velocity collapse + `380,884` handed-back attempts.
  - `RuleR7WarRoom.tsx`: filterable by domain (`ALL 52 | MATH & FORMAL 32 | CYBER, SRE & WEB 20`), by all 10 Rule R7 class pills, and full-text search; expandable forensic evidence cards with clickable GitHub file/line links and *"How `right2solve.com` / `0thernes` mechanically prevents this"*.
  - `SecurityHeaderDiffTable.tsx`: side-by-side matrix comparing `right2solve.com` vs `lefttosolve.com` vs `wiki.lefttosolve.com` across CSP, HSTS, COOP, CORP, Permissions-Policy, XFO, `security.txt`, JSON-LD, `canonical`, `/countries`, and API TTFB/size, with a live re-check trigger hitting `/api/web-forensics`.
  - `KaTeXFormula.tsx` (compile-time formulas only — zero external HTML injection), `AxiomReceiptBlock.tsx` (verbatim Lean `#print axioms`), `CitationCopyBox.tsx` (BibTeX & CFF copy).
- [ ] **Step 4: Typecheck and lint**
  - Run inside `web/`: `npx tsc --noEmit && npm run lint`
  - Expected: `0` TypeScript errors, `0` ESLint errors.
- [ ] **Step 5: Commit Task 5 straight to `main`**
  - Run: `git add web/src/ && git commit -m "feat(ui): build cyber-crimson HUD, Three.js 3D verification lattice, ECharts analytics, and Rule R7 war room"`

---

### Task 6: All 7 Application Routes + Full Playwright E2E, Zero-404, CSP, Header & Visual Verification

**Files:**
- Create: `web/src/app/page.tsx`, `web/src/app/scorecard/page.tsx`, `web/src/app/audit/page.tsx`, `web/src/app/explorer/page.tsx`, `web/src/app/forensics/page.tsx`, `web/src/app/paper/page.tsx`, `web/src/app/verify/page.tsx`
- Test: `web/tests/e2e.spec.ts`

**Interfaces:**
- Consumes: All components from Task 5 and APIs/loaders from Task 4.
- Produces: Complete 7-route production Next.js build (`next build`) verified live via Playwright against `next start` covering every Review Focus edge case.

- [ ] **Step 1: Implement all 7 App Router pages with per-route metadata, `rel="canonical"`, OpenGraph, and JSON-LD**
  - `/` (Executive Command Deck: Hero 3D Lattice + Headline KPI Strip + Live Delta + Quick ORMEC Simulator + Top War Room Excerpts + Honest Epistemic Ledger)
  - `/scorecard` (Full 32-Benchmark Matrix + Full ORMEC Simulator + Top-25 X-Ray + 1,237-Solver Scatter & Paginated Table + Dec 4→5 Historical Surge Drawer)
  - `/audit` (Full 52-Finding Dual 10-Class Rule R7 War Room)
  - `/explorer` (Searchable 40 Tier-I Papers + 17 Tier-II Builds + 120 Ledger Distribution + 9 External Resolutions + 4 Sovereign LTS Bridges)
  - `/forensics` (Live Passive Cyber/SRE/DevSecOps Header Diff + Latency/Payload/SEO Audit + Live Probe Inspector)
  - `/paper` (Interactive White Paper Reader w/ KaTeX + PDF Preview/Download + BibTeX/CFF + CRediT & AI Disclosure)
  - `/verify` (Verbatim Lean 4.35.0 `#print axioms`, 6-Kernel Replay Instructions, SHA-256 Manifests, Tamper Test Receipts, One-Command Clean-Clone Replication)
- [ ] **Step 2: Write comprehensive Playwright test suite (`web/tests/e2e.spec.ts`)**
  - Crawls all 7 routes + `/.well-known/security.txt` + `/robots.txt` + `/sitemap.xml` + `/llms.txt` + `/openapi.json` + all 7 `/api/*` routes → asserts HTTP `200`, `0` broken internal links, `0` console errors, `0` CSP violations!
  - Asserts exact A+ HTTP security headers on every route (`Strict-Transport-Security`, `Content-Security-Policy`, `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `Permissions-Policy`, `Cross-Origin-Opener-Policy`, `Cross-Origin-Resource-Policy`).
  - **Review Focus #4:** Tests `reducedMotion: "reduce"` + `375x812` mobile viewport → verifies `LatticeFallbackSvg` renders cleanly and `document.documentElement.scrollWidth <= window.innerWidth`.
  - **Review Focus #5:** Tests `?mode=arena` vs `?mode=referee` toggle → verifies framing headings change while KPI figures (`227,377`, `40`, `52`, `0 / 2,000`), Lean axioms, and honest-loss cells remain byte-identical.
  - Captures full-page desktop & mobile screenshots into `web/test-results/` for visual inspection via `read_file`!
- [ ] **Step 3: Run `npm run build` and execute Playwright against live `next start`**
  - Run inside `web/`: `npm run build && npx playwright test`
  - Expected: Clean production build, 100% Playwright tests PASS (`0` CSP errors, `0` 404s, `0` console errors).
- [ ] **Step 4: Visually inspect rendered screenshots via `read_file` and polish any layout/contrast/typography imperfections**
- [ ] **Step 5: Commit Task 6 straight to `main`**
  - Run: `git add web/ && git commit -m "feat(web): ship all 7 routes with Playwright zero-404, CSP, header, mobile, and dual-voice E2E verification"`

---

### Task 7: Publication-Grade AMS-LaTeX White Paper & arXiv Bundle (`paper/`, `dist/`)

**Files:**
- Create: `scripts/generate_paper_figures.py`
- Create: `paper/figures/fig1_ormec_composite.pdf`, `paper/figures/fig2_lts_noise_breakdown.pdf`, `paper/figures/fig3_solver_signal_vs_noise.pdf`, `paper/figures/fig4_rule_r7_dual_audit.pdf` (plus PNG previews)
- Create: `paper/main.tex`, `paper/references.bib`
- Create: `dist/Donahue_2026_right2solve_forensic_audit.pdf`, `dist/arxiv_submission.tar.gz`
- Modify: `web/public/paper/Donahue_2026_right2solve_forensic_audit.pdf` (byte-identical frozen copy)

**Interfaces:**
- Consumes: `data/*.json` (Task 2) and verbatim `#print axioms` output from `lean/VerifyAxioms.lean` (Task 3).
- Produces: Publication-grade AMS-LaTeX PDF (`0` undefined refs, `0.00 pt` overfull/underfull hboxes, every page visually verified via `read_file`) and clean-room verified `dist/arxiv_submission.tar.gz`.

- [ ] **Step 1: Generate 4 publication-grade high-DPI vector/PNG figures directly from `data/*.json` via `scripts/generate_paper_figures.py`**
  - Visually inspect all 4 PNG figures via `read_file` to ensure zero clipped labels or overlapping annotations.
- [ ] **Step 2: Author `paper/main.tex` and `paper/references.bib`**
  - Load `\usepackage[obeyspaces,spaces]{url}` BEFORE `hyperref`, `\usepackage{placeins}` + `\FloatBarrier` at section boundaries, explicit clickable DOI/URL `note`/`howpublished` fields in `references.bib` (since `amsplain.bst` ignores `doi`/`eprint`).
  - Cover all 7 sections: Executive Verdict & Methodology; Forensic X-Ray of Single-Kernel Proof Mills; The `0thernes` Multi-Kernel Frontier Corpus; 32-Benchmark Matrix & Lean-Verified Entity-Blind `ORMEC` Algebra (with exact theorem statements & verbatim `#print axioms`); Dual 10-Class Rule R7 Audit (`32` Math/Formal + `20` Cyber/SRE/Web); `right2solve.com` Reference Counter-Architecture; Honest Limitations, Where LTS Wins, Threats to Validity, CRediT & Transparent AI Disclosure, Replication Protocol, and Live-Verified References.
- [ ] **Step 3: Compile with `C:\Users\Alexa\.local\bin\tectonic.exe` and audit logs for `0` warnings / `0.00 pt` hboxes**
  - Run: `C:\Users\Alexa\.local\bin\tectonic.exe -X compile paper/main.tex --outdir paper/build --keep-intermediates`
  - Inspect Tectonic output & `.log` confirming `0` undefined refs/citations, `0` overfull/underfull hboxes.
- [ ] **Step 4: Render every PDF page to PNG and visually inspect EVERY page via `read_file`**
  - Fix any layout, float, table overflow, or spacing issues until spotless.
- [ ] **Step 5: Freeze `dist/Donahue_2026_right2solve_forensic_audit.pdf`, mirror to `web/public/paper/`, build & clean-room compile `dist/arxiv_submission.tar.gz` in a temp dir**
  - Verify byte-identical SHA-256 between `dist/` and `web/public/paper/`.
- [ ] **Step 6: Commit Task 7 straight to `main`**
  - Run: `git add scripts/generate_paper_figures.py paper/ dist/ web/public/paper/ && git commit -m "docs(paper): publish Tectonic AMS-LaTeX white paper, verified figures, and clean-room arXiv bundle"`

---

### Task 8: Informational CI, Cryptographic Provenance, Full Verification Sweep & Pre-Release Audit

**Files:**
- Create: `.github/workflows/ci.yml`
- Modify: `CLAIMS.md`, `README.md`, `repo.yaml`, `CHECKSUMS.sha256`, `MANIFEST.sha256`, `web/public/llms-full.txt`, `docs/plan/checklist.md`

**Interfaces:**
- Produces: Complete informational CI workflow (Web build/Vitest/Playwright + Lean 6-kernel/axiom/tamper + Python oracle/pytest + Tectonic paper + `actions/attest-build-provenance` SLSA attestation), closed `CLAIMS.md` ledger (`0` unverified public claims), `CHECKSUMS.sha256` == `MANIFEST.sha256`, DigiCert RFC 3161 `.tsr` + OpenTimestamps `.ots` stamps, green `Audit-Repo.ps1`.

- [ ] **Step 1: Write `.github/workflows/ci.yml` (informational only, no gating rules per `R1`–`R3`)**
  - Jobs: `python-oracle-and-data` (`--verify-only` + `pytest`), `lean-six-kernels` (`lake build --wfail`, `verify_lean_six_kernels.sh`, live negative tamper test, `check_readme_axioms.py`), `web-verify` (`tsc --noEmit`, `lint`, `vitest`, `next build`, Playwright zero-404/CSP/headers), `paper-tectonic` (compile `main.tex`), `provenance` (`actions/attest-build-provenance` on PDF, arXiv tarball, and checksums).
- [ ] **Step 2: Close `CLAIMS.md` with real command outputs & verbatim `#print axioms`, update `README.md`, `repo.yaml` (`A01`–`A45`, `B01`–`B45` with honest `done`/`n/a` reasons), and regenerate `llms-full.txt`, `CHECKSUMS.sha256`, `MANIFEST.sha256`**
- [ ] **Step 3: Stamp `MANIFEST.sha256` via DigiCert RFC 3161 TSA (`.tsr`) and Bitcoin OpenTimestamps (`.ots`, if CLI available; otherwise document status honestly)**
- [ ] **Step 4: Run complete local verification sweep (Verification-Before-Completion bar)**
  - Run: `python3.13 scripts/build_datasets.py --verify-only`, `python3.13 -m pytest`, `lake build --wfail` + `leanchecker --fresh`, `npm run lint && npx tsc --noEmit && npm test && npm run build && npx playwright test`, `pwsh -File scripts/Audit-Repo.ps1`
  - Expected: Every single command exits `0` with verbatim output recorded.
- [ ] **Step 5: Commit Task 8 straight to `main`**
  - Run: `git add -A && git commit -m "chore(ci): add informational 6-kernel/web/SLSA CI, close CLAIMS.md, and seal SHA-256 + RFC 3161 provenance"`

---

### Task 9: GitHub Release (`0thernes/right2solve`), Vercel Production Deploy + Rollback Drill, Squarespace DNS Cutover (`right2solve.com`) & `0thernes-research-archive` Registration

**Files:**
- Modify: `docs/deploy.md`, `docs/runbook.md` (record live Vercel URLs, rollback drill output, SWHID)
- Modify (in `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\0thernes-research-archive`): `repos/right2solve` submodule, `papers/0TH-2026-041_right2solve/`, `registry/PAPERS.json`, `registry/RESULTS_LEDGER.json`, `registry/SWH_SNAPSHOTS.json`, `CHECKSUMS.sha256`

**Interfaces:**
- Requires owner interactive sign-in (zero raw passwords handled by agent): `gh auth login`, `npx vercel login`, Squarespace Domains DNS panel.
- Produces: Live `https://github.com/0thernes/right2solve` + `v1.0.0` release (attaching frozen PDF, arXiv tarball, raw LTS evidence archive + SHA-256), live Software Heritage SWHID, live `https://right2solve.com` & `https://www.right2solve.com` serving A+ security headers + HTTP `200`, recorded `P8.10` Vercel rollback drill, and green `0thernes-research-archive` registration (`verify_archive.py --sync` + `pytest`).

- [ ] **Step 1: Pause cleanly for owner `gh auth login` (if keyring token still invalid), create `github.com/0thernes/right2solve`, push `main`, tag `v1.0.0` (plain unsigned tag per `R1`), publish GitHub Release with frozen PDF, arXiv tarball, and SHA-256-verified raw LTS evidence zip**
- [ ] **Step 2: Request Software Heritage snapshot (`POST https://archive.softwareheritage.org/api/1/origin/save/git/url/https://github.com/0thernes/right2solve`) and verify GitHub Actions CI run**
- [ ] **Step 3: Deploy `web/` to Vercel (`npx vercel` preview → `npx vercel --prod`), run live header & route verification against Vercel URL, execute & record `P8.10` rollback drill (`vercel rollback` → re-promote) in `docs/deploy.md`**
- [ ] **Step 4: Add `right2solve.com` & `www.right2solve.com` in Vercel Domains (`npx vercel domains add`), guide owner (or use browser pane with owner login) to set Vercel's `A` + `CNAME` DNS records in Squarespace Domains, and verify live `https://right2solve.com` TLS 1.3 + A+ headers + `/api/health` + `/api/live-delta`**
- [ ] **Step 5: Register `0thernes/right2solve` (`0TH-2026-041`) inside `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\0thernes-research-archive`, run `verify_archive.py --sync` & `pytest`, commit and push straight to `main`**
