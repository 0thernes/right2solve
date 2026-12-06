# Build Pipeline Models v1.1.1: Project Checklist (`checklist.md`)

Tracks phases `P0`–`P11` honestly for `0thernes/right2solve`. Checked (`[x]`) ONLY where artifacts exist and are verified; `[ ]` remains open for public release, external deployment, and post-launch operations.

## P0 Idea and red-team
- [x] P0.01 Write the one-liner (`docs/plan/00-idea.md`)
- [x] P0.02 Find the Purple Cow angle (`docs/plan/00-idea.md`)
- [x] P0.03 Break the frame (`docs/plan/00-idea.md`)
- [x] P0.04 Size the upside (`docs/plan/00-idea.md`)
- [x] P0.05 Apply a margin of safety (`docs/plan/00-idea.md`)
- [x] P0.06 Red-team the idea (`docs/plan/00-redteam.md`)
- [x] P0.07 Write kill criteria (`docs/plan/kill-criteria.md`)
- [x] P0.08 Decide the appetite (`docs/plan/00-idea.md` — 7 days ending 2026-12-11)
- [x] P0 Exit criteria met (`docs/plan/00-idea.md`, `00-redteam.md`, `kill-criteria.md`)

## P1 Problem, user and market validation
- [ ] P1.01–P1.07 User/demand log (`n/a` formal demand test for solo open scientific audit: problem empirically evidenced by public `lefttosolve.com` HTTP/ledger audit; technical feasibility spikes executed in Tasks 2–4)

## P2 Requirements and success metrics
- [x] P2.01 Write problem, users, scope, and >=3 non-goals (`docs/plan/02-requirements.md`)
- [x] P2.02 List numbered user journeys (`docs/plan/02-requirements.md`)
- [x] P2.03 Write Given/When/Then acceptance criteria (`docs/plan/02-requirements.md`)
- [x] P2.04 Set measurable NFRs (`docs/plan/02-requirements.md`)
- [x] P2.05 Define success metrics (`docs/plan/02-metrics.md`)
- [x] P2.06 Prioritize with MoSCoW (`docs/plan/02-requirements.md`)
- [x] P2.07 Seed `CLAIMS.md` with planned claims marked `unverified` (`CLAIMS.md` — now closed for local verification in P7)
- [x] P2 Exit criteria met

## P3 Systems design and architecture
- [x] P3.01 C4 L1 + L2 Mermaid diagrams (`docs/architecture.md`)
- [x] P3.02 Data model (`docs/data-model.md`)
- [x] P3.03 External contract (`api/openapi.yaml` + `web/public/openapi.json`)
- [x] P3.04 Threat model (`docs/threat-model.md`)
- [x] P3.05 Cost model with sourced unit prices (`docs/cost-model.md`)
- [x] P3.06 Scaling plan (`docs/architecture.md`)
- [x] P3.07 Failure-mode review (`docs/failure-modes.md`)
- [x] P3.08 Record ADRs (`docs/adr/README.md`, `0001`–`0004`)
- [x] P3.09 Observability & `/api/health` plan (`docs/architecture.md`, `web/src/app/api/health/route.ts`)
- [x] P3 Exit criteria met

## P4 Stack selection
- [x] P4.01–P4.04 Candidates, weighted matrix, boring-tech bias, build-vs-buy (`docs/stack-matrix.md`)
- [x] P4.05 AI models (`n/a` — platform calls zero runtime AI models)
- [x] P4.06 Deploy target & rollback ADR (`docs/adr/0001-runtime-and-stack.md`, `docs/deploy.md`)
- [x] P4.07 Third-party licenses checked (`THIRD_PARTY_NOTICES.md` including vendored OFL-1.1 fonts)
- [x] P4 Exit criteria met

## P5 Repo and environment setup
- [ ] P5.01 Create GitHub remote `0thernes/right2solve` and push `main` (local `main` initialized and verified; remote push pending public release)
- [x] P5.02 Add Build Standard minimum core (governance, automated tests, and informational `.github/workflows/ci.yml` complete)
- [x] P5.03 Pin toolchains and lockfiles (`lean/lean-toolchain`, `lean/lake-manifest.json`, `web/package-lock.json`)
- [x] P5.04 Clean-clone verification commands pass (`build_datasets.py --verify-only`, `verify_scoring_oracle.py`, `pytest`, `lake build --wfail`, `npm run typecheck && npm test && npm run build && npx playwright test`)
- [x] P5.05 `.env.example` created with zero secrets (`A24`/`A33`)
- [x] P5.06 `AGENTS.md` names current phase `P7` and links both standards, with `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`, `llms-full.txt`
- [x] P5.07 Dev container rationale documented in `AGENTS.md`

## P6 Build in vertical slices (Tasks 2–7 — Complete)
- [x] P6.01 Plan ordered vertical slices (`docs/plan/slices.md`)
- [x] P6.02–P6.08 Implementation, formal proofs, web platform, Playwright E2E, and 23-page Tectonic monograph slices complete

## P7 Verify (Current Phase — Local Verification & Provenance Complete)
- [x] P7.01 Pick verification depth (`docs/verification.md`)
- [x] P7.02 Close `CLAIMS.md` with exact commands, exit codes, and honest pre-release boundaries (`CLAIMS.md`)
- [x] P7.03 Run full Python (`8/8`), Lean 6-kernel (`48/48`, `0` `Classical.choice`), Vitest (`19/19`), Playwright E2E (`5/5`), and Tectonic clean-room checks
- [x] P7.04 Seal deterministic `CHECKSUMS.sha256` == `MANIFEST.sha256` and DigiCert RFC 3161 timestamp (`MANIFEST.sha256.tsr`)
- [ ] P7.05 External independent third-party replication (`B44: todo`, post-release)

## P8 CI/CD and deploy (CI Ready; Live Deploy Pending Public Release)
- [x] P8.01 Add strictly informational `.github/workflows/ci.yml` (`python-data-and-oracle` Linux/Windows matrix, `lean-six-kernels`, `web-verify`, `paper-tectonic`, `provenance` SLSA attestation)
- [ ] P8.02–P8.11 GitHub remote push, live CI run, Vercel preview & production deploy, `vercel rollback` drill, DNS cutover (`right2solve.com`), `v1.0.0` release & SWHID archival (pending public release)

## P9–P11 Ship, Operate & Iterate (Post-Release)
- [ ] P9–P11 Launch assets, `0thernes-research-archive` registration, SLO monitoring, post-launch review (`2026-12-12`)
