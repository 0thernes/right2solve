# Build Pipeline Models v1.1.1: Project Checklist (`checklist.md`)

Tracks phases `P0`–`P11` honestly for `0thernes/right2solve`. Checked (`[x]`) ONLY where Task 1 artifacts exist and are verified; `[ ]` remains open for Tasks 2–9.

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
- [ ] P1.01–P1.07 User/demand log (`n/a` formal demand test for solo open scientific audit: problem empirically evidenced by public `lefttosolve.com` HTTP/ledger audit; technical feasibility spikes execute directly in Tasks 2–4)

## P2 Requirements and success metrics
- [x] P2.01 Write problem, users, scope, and >=3 non-goals (`docs/plan/02-requirements.md`)
- [x] P2.02 List numbered user journeys (`docs/plan/02-requirements.md`)
- [x] P2.03 Write Given/When/Then acceptance criteria (`docs/plan/02-requirements.md`)
- [x] P2.04 Set measurable NFRs (`docs/plan/02-requirements.md`)
- [x] P2.05 Define success metrics (`docs/plan/02-metrics.md`)
- [x] P2.06 Prioritize with MoSCoW (`docs/plan/02-requirements.md`)
- [x] P2.07 Seed `CLAIMS.md` with planned claims marked `unverified` (`CLAIMS.md`)
- [x] P2 Exit criteria met

## P3 Systems design and architecture
- [x] P3.01 C4 L1 + L2 Mermaid diagrams (`docs/architecture.md`)
- [x] P3.02 Data model (`docs/data-model.md`)
- [x] P3.03 External contract (`api/openapi.yaml`)
- [x] P3.04 Threat model (`docs/threat-model.md`)
- [x] P3.05 Cost model with sourced unit prices (`docs/cost-model.md`)
- [x] P3.06 Scaling plan (`docs/architecture.md`)
- [x] P3.07 Failure-mode review (`docs/failure-modes.md`)
- [x] P3.08 Record ADRs (`docs/adr/README.md`, `0001`–`0004`)
- [x] P3.09 Observability & `/api/health` plan (`docs/architecture.md`)
- [x] P3 Exit criteria met

## P4 Stack selection
- [x] P4.01–P4.04 Candidates, weighted matrix, boring-tech bias, build-vs-buy (`docs/stack-matrix.md`)
- [x] P4.05 AI models (`n/a` — platform calls zero runtime AI models)
- [x] P4.06 Deploy target & rollback ADR (`docs/adr/0001-runtime-and-stack.md`, `docs/deploy.md`)
- [x] P4.07 Third-party licenses checked (`THIRD_PARTY_NOTICES.md`)
- [x] P4 Exit criteria met

## P5 Repo and environment setup (Current Phase — Task 1)
- [ ] P5.01 Create GitHub remote `0thernes/right2solve` and push `main` (local `main` initialized in Task 1; remote push in Task 9)
- [ ] P5.02 Add Build Standard minimum core (governance/docs complete in Task 1; automated tests & informational CI land in Tasks 2–8)
- [ ] P5.03 Pin toolchains and lockfiles (Tasks 2–4)
- [ ] P5.04 Clean-clone `just setup` & `just test` exit 0 (Tasks 2–6)
- [x] P5.05 `.env.example` created with zero secrets (`A24`/`A33`)
- [x] P5.06 `AGENTS.md` names current phase `P5` and links both standards, with `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`
- [x] P5.07 Dev container rationale documented in `AGENTS.md`

## P6 Build in vertical slices (Tasks 2–7)
- [x] P6.01 Plan ordered vertical slices (`docs/plan/slices.md`)
- [ ] P6.02–P6.08 Implementation, tests, and manuscript slices (Tasks 2–7)

## P7 Verify (Tasks 2–8)
- [x] P7.01 Pick verification depth (`docs/verification.md`)
- [ ] P7.02–P7.09 Close `CLAIMS.md`, E2E, benchmarks, security scans, review logs (Tasks 2–8)

## P8 CI/CD and deploy (Tasks 8–9)
- [ ] P8.01–P8.11 Informational CI, preview, Vercel production deploy, rollback drill, release tag (Tasks 8–9)

## P9–P11 Ship, Operate & Iterate (Task 9 & Post-Release)
- [ ] P9–P11 Launch assets, SLO monitoring, post-launch review (`2026-12-12`)
