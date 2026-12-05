# P2 · Requirements & Acceptance Criteria (`02-requirements.md`)

## Problem (`P2.01`)

Automated mathematical-benchmarking leaderboards can present raw PR counts (`954,140` points across `35,558` PRs) alongside broken web/SRE plumbing without separating formal TCB rigor, academic provenance, review defect rates, or operational security from raw throughput. Researchers need an independently reproducible, entity-blind verification suite and reference counter-architecture.

## Users (`P2.01`)

1. **Formal-Methods Researchers & Mathematicians:** Inspect Lean 4.35.0 axiom profiles, statement fidelity, DOI/SWHID provenance, and honest scope limits.
2. **SRE / Application Security Engineers:** Audit passive HTTP headers, CSP XSS posture, latency/payload budgets, and live-fallback reliability.
3. **AI Benchmark Evaluators & Readers:** Compare systems interactively via weights, scatter distributions, and downloadable AMS-LaTeX evidence.

## Scope (`P2.01`)

- Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 library (`lean/Right2SolveScoring`) + Python `Fraction` oracle + strict TypeScript engine.
- Five SHA-256-locked derived JSON datasets (`scorecard`, `solvers`, `audit`, `explorer`, `web_forensics_baseline`).
- Seven-route Next.js 16 App Router platform (`/` `/scorecard` `/audit` `/explorer` `/forensics` `/paper` `/verify`) and seven `/api/*` Route Handlers on Vercel (`right2solve.com`).
- Tectonic AMS-LaTeX white paper (`dist/Donahue_2026_right2solve_forensic_audit.pdf` + `dist/arxiv_submission.tar.gz`).

## Non-Goals (`P2.01`)

1. No user accounts, login, comments, cookies, relational database, or third-party analytics trackers.
2. No active offensive scanning, fuzzing, or unthrottled scraping against `lefttosolve.com`, and zero calls to `/api/desk/` or `/api/verdict`.
3. No claims of peer review or retiring Mega-Atlas grand problems (`0 / 2,000` retired), and zero unformed LLC legal assertions.
4. No gating CI checks, git hooks, PR templates, or branch protection (`R1`–`R4`).

## User Journeys & Acceptance Criteria (`P2.02`, `P2.03`)

1. **Journey J1 — Explore Entity-Blind ORMEC Weights & Honest Loss Boundary (`/`, `/scorecard`)**
   - *Flow:* User opens `/` or `/scorecard`, adjusts `ASOI`/`FVTAI`/`RSEI`/`RCTI` sliders, views live ranked bars and simplex theorem badge.
   - *Criteria:* **Given** any slider weights including boundaries `wC in {0, 50, 100}`, **When** `normalizeWeights` and `computeOrmec1000` run, **Then** weights sum to `100` with zero `NaN`, matching Lean `ormec1000` bit-exactly; `wC <= 50` shows `0thernes` strictly leading and `wC = 100` shows `jleguina` leading.
2. **Journey J2 — Filter `1,237` Solvers & `52` Rule R7 Findings (`/scorecard`, `/audit`)**
   - *Flow:* User searches/paginates solvers or filters findings by domain (`32` Math/Formal, `20` Cyber/SRE/Web) and Rule R7 class (`10` classes).
   - *Criteria:* **Given** valid parameters, **When** calling `/api/solvers` or `/api/audit`, **Then** HTTP `200` returns within payload budget (`< 25 KB`/page, `< 55 KB` audit); **Given** invalid parameters (`limit=999999`, `page=-1`, `class=../../etc/passwd`), **Then** HTTP `400` JSON `ErrorResponse` returns with zero raw reflection.
3. **Journey J3 — Toggle Dual-Voice Register Without Data Drift (Global Header)**
   - *Flow:* User toggles `ARENA / BROLY MODE` ↔ `FIELDS / REFEREE MODE` or loads `?mode=referee`.
   - *Criteria:* **Given** any route, **When** switching voice mode, **Then** headline prose shifts register while every KPI number, DOI, SWHID, Lean axiom block, and LTS-win table remains byte-identical.
4. **Journey J4 — Inspect Passive Live Forensics & Upstream Resilience (`/forensics`, `/api/live-delta`)**
   - *Flow:* User views live vs pinned baseline probes and triggers manual re-check.
   - *Criteria:* **Given** upstream `lefttosolve.com` timeout, HTTP `500`, `403`, or malformed HTML, **When** `/api/live-delta` resolves, **Then** it responds in `< 6,000 ms` with HTTP `200`, valid Zod payload, and `freshness: "pinned_baseline"`.
5. **Journey J5 — Verify Formal Proofs, Citations & Paper Offline (`/explorer`, `/paper`, `/verify`)**
   - *Flow:* User inspects `#print axioms`, copies BibTeX/CFF, downloads frozen PDF, or follows clean-clone verification commands.
   - *Criteria:* **Given** clean clone, **When** running `build_datasets.py --verify-only`, `lake build --wfail`, and Tectonic compilation, **Then** all checks exit `0` with `0` undefined LaTeX refs and `0.00 pt` hboxes.

## Non-Functional Requirements (`P2.04`)

| Category | Requirement | Target / Threshold | Verification Method |
|---|---|---|---|
| Payload Budget (`A37`) | `/api/health` | `< 1 KB` | Vitest + Playwright |
| Payload Budget (`A37`) | `/api/scorecard` | `< 45 KB` | pytest + Vitest |
| Payload Budget (`A37`) | `/api/solvers` paginated (`limit <= 100`) / `?view=scatter` | `< 25 KB` / `< 45 KB` gzipped | pytest + Vitest |
| Payload Budget (`A37`) | `/api/audit` / `/api/explorer` / `/api/live-delta` / `/api/web-forensics` | `< 55 KB` / `< 65 KB` / `< 15 KB` / `< 25 KB` | pytest + Vitest |
| Latency | Warm `/api/health` and cached routes | `< 50 ms` warm `/api/health`; `< 6,000 ms` worst-case `/api/live-delta` | Vitest timeout injection + live curl |
| Security Headers | CSP (`no unsafe-eval`), HSTS `preload`, `XFO: DENY`, `nosniff`, `Permissions-Policy`, `COOP`, `CORP` | `100%` of routes & `0` CSP console errors | Playwright header & console check |
| Availability / Resilience | Upstream failure fallback | HTTP `200` (`pinned_baseline`), `0` unhandled exceptions | Vitest failure-injection tests |
| Privacy & Storage | User accounts, DB, cookies, third-party trackers | `0` (`n/a` personal data) | Code audit & Playwright cookie check |
| Accessibility & Mobile | WCAG AA contrast, `prefers-reduced-motion`, `375x812` mobile viewport | `0` horizontal overflow (`scrollWidth <= innerWidth`), 2D SVG fallback | Playwright E2E + Axe/manual check |
| Platform Cost | Monthly runtime & hosting ceiling | `<= $20/mo` (`$0/mo` Hobby baseline) | `docs/cost-model.md` |

## MoSCoW Prioritization (`P2.06`)

- **Must (Fits 7-day appetite):** Data pipeline + Python oracle; Lean 4.35.0 entity-blind proofs; 7 Next.js routes + 7 APIs + A+ headers; Dual-Voice toggle + ECharts + reduced-motion SVG lattice; 3D WebGL lattice; Playwright E2E; Tectonic PDF + arXiv bundle; Vercel + `right2solve.com` cutover.
- **Should:** GitHub Actions 6-kernel + SLSA CI, RFC 3161 `.tsr` + `.ots`, Software Heritage snapshot, `0thernes-research-archive` registration.
- **Could:** Extended `docs/faq.md` and `docs/glossary.md` companion glossaries post-`v1.0.0`.
- **Won't:** User logins, comments, database storage, active vulnerability scanners, or gating CI rules.
