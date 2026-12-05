# Architecture (`docs/architecture.md`)

`right2solve.com` (`0thernes/right2solve`) is a stateless, zero-database, zero-account scientific benchmarking platform, Lean 4.35.0 formal verification suite, and Tectonic AMS-LaTeX white paper repository built under **Target Profile T02** (adapted without user DB/auth) and **Deploy Target D02** (Vercel).

## C4 Level 1 — System Context (`P3.01`)

```mermaid
flowchart LR
  User["Researcher / Auditor / SRE (Browser or CLI)"] -->|"HTTPS GET (?mode=arena or referee)"| R2S["right2solve.com Platform (Next.js 16 on Vercel)"]
  User -->|Clean-clone CLI| Repo["0thernes/right2solve Monorepo (Lean 4.35.0 + Python + Tectonic)"]
  R2S -->|Passive stream-capped HTTP GET <= 64 KB, 5s timeout| LTS["lefttosolve.com (Public HTML & /countries)"]
  R2S -->|Passive HTTP GET raw JSON, 5s timeout| Archive["raw.githubusercontent.com/0thernes/0thernes-research-archive"]
  Dev["Solo Maintainer"] -->|Direct trunk commits to main| GitHub["GitHub (0thernes/right2solve + Informational CI)"]
  GitHub -->|Automated deploy| R2S
```

## C4 Level 2 — Container Diagram (`P3.01`)

```mermaid
flowchart TD
  Browser["Client Browser (React 19 + Tailwind v4 + Lazy Three.js + ECharts + KaTeX)"]
  Edge["Vercel Edge & Security Headers (CSP, HSTS preload, COOP, CORP, XFO DENY)"]
  App["Next.js 16 App Router (7 Pages: /, /scorecard, /audit, /explorer, /forensics, /paper, /verify)"]
  API["Next.js Route Handlers (/api/health, /scorecard, /solvers, /audit, /explorer, /live-delta, /web-forensics)"]
  Engine["TS Scoring & Schema Core (src/lib/scoring.ts + zod schemas, Lean-parity integer arithmetic)"]
  Cache["Next.js Data Cache (revalidate: 600s) + CDN SWR (s-maxage=600, swr=3600)"]
  Data["Derived JSON Artifacts (data/*.json + SHA-256 MANIFEST)"]
  Lean["Lean 4.35.0 Verification Suite (lean/Right2SolveScoring, zero-Mathlib, zero-Classical.choice)"]
  Oracle["Python Exact Fraction Oracle & Dataset Pipeline (scripts/)"]
  Paper["Tectonic AMS-LaTeX Manuscript (paper/main.tex -> dist/*.pdf & arxiv_submission.tar.gz)"]

  Browser --> Edge --> App
  App --> API
  Browser -->|Filter/Poll JSON| API
  API --> Engine
  API --> Data
  API -->|Live lightweight probes| Cache
  Oracle -->|Generates + SHA-256 locks| Data
  Oracle <-->|Differential parity| Lean
  Lean <-->|Bit-exact parity| Engine
  Data -->|Figures & tables| Paper
```

## Scaling Plan (`P3.06`)

Because every curated dataset (`scorecard`, `solvers`, `audit`, `explorer`, `web_forensics_baseline`) is compact, static-JSON backed, and read-only (`0` DB writes), scaling bottlenecks are bounded to bandwidth and upstream probe fan-out:

| Tier / Load | Primary Bottleneck | Trigger Metric | Mitigation / Action |
|---|---|---|---|
| **Baseline (`0–10k` req/mo)** | Upstream LTS probe latency (`/countries`, `/`) on cache miss | `/api/live-delta` miss latency `> 2,500 ms` | `revalidate: 600` Next.js Data Cache + CDN `s-maxage=600, stale-while-revalidate=3600` coalesces concurrent viewers to `<= 1` upstream fetch per 10 min per edge region. |
| **Spike (`10k–500k` req/mo)** | Vercel Hobby `100 GB/mo` Fast Data Transfer cap or unpaginated table transfers | Monthly bandwidth `>= 70 GB` (`70%` budget warning) | Strict `A37` route byte budgets (`< 25 KB`/page on `/api/solvers`, gzipped scatter `< 45 KB`), `limit <= 100` Zod clamp, CDN caching. |
| **Sustained High (`> 1M` req/mo)** | Hobby tier non-commercial / transfer ceiling | Bandwidth `>= 95 GB/mo` or `>= 8M` edge requests | Upgrade to Vercel Pro (`$20/mo` with `1 TB` transfer & `10M` edge requests) or shift static routes + precomputed JSON snapshots to Cloudflare Pages (`D03`). |

## Observability (`P3.09`, `A34`)

- **Health Endpoint (`GET /api/health`):** Returns `< 1 KB` JSON (`status`, `version` from `VERSION`, `dataset_sha256_ok`, `uptime_s`, `checked_utc`) with HTTP `200` and `no-store` for uptime checks.
- **Structured Runtime Signals:** Every `/api/live-delta` and `/api/web-forensics` probe records `freshness` (`"live"` vs `"pinned_baseline"` vs `"pinned_snapshot"`), `ttfb_ms`, `http_status`, and bounded error code (never logging raw query reflections or headers containing credentials).
- **Automated Regression Signals:** Informational CI checks `A37` payload bytes, Vitest failure-injection fallbacks, Lean `leanchecker --fresh`, and Playwright zero-404 / zero-CSP-violation runs on every push to `main`.

## Decisions & Security Boundaries

- Architecture choices are recorded in [adr/](adr/).
- Security boundaries and STRIDE/OWASP controls are detailed in [threat-model.md](threat-model.md).
