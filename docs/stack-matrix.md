# Stack Selection Matrix (`docs/stack-matrix.md`)

Evaluated per Build Pipeline Models `P4.01`–`P4.04` with weighted criteria (`1–5` score per dimension, higher is better), boring-technology bias, and explicit build-vs-buy exit paths.

## Decision Weights

`NFR Fit (30%) + Maturity & Reliability (25%) + AI/Tooling Fluency (20%) + Cost & Lock-In Independence (15%) + Author Familiarity (10%)`

## Layer Evaluations (`P4.01`, `P4.02`)

### 1. Web Framework & API Surface
| Candidate | NFR (30) | Maturity (25) | Fluency (20) | Cost/Exit (15) | Familiarity (10) | Weighted Total | Choice |
|---|---|---|---|---|---|---|---|
| **Next.js 16 (App Router) + TypeScript + Zod** | 5 (1.50) | 5 (1.25) | 5 (1.00) | 4 (0.60) | 5 (0.50) | **4.85** | **CHOSEN** (`ADR-0001`) |
| Static Astro + GitHub Actions Cron | 3 (0.90) | 4 (1.00) | 4 (0.80) | 5 (0.75) | 3 (0.30) | 3.75 | Rejected (weak live probe API + dynamic filtering) |
| Vite SPA + Separate API Worker | 3 (0.90) | 4 (1.00) | 4 (0.80) | 4 (0.60) | 4 (0.40) | 3.70 | Rejected (weak SSR SEO / JSON-LD / split headers) |

### 2. Styling & Design System
| Candidate | NFR (30) | Maturity (25) | Fluency (20) | Cost/Exit (15) | Familiarity (10) | Weighted Total | Choice |
|---|---|---|---|---|---|---|---|
| **Tailwind CSS v4 + Custom Cyber-Crimson CSS Tokens** | 5 (1.50) | 5 (1.25) | 5 (1.00) | 5 (0.75) | 5 (0.50) | **5.00** | **CHOSEN** (`ADR-0002`) |
| Bootstrap 5 + Custom Sass Overrides | 3 (0.90) | 5 (1.25) | 4 (0.80) | 5 (0.75) | 4 (0.40) | 4.10 | Rejected (specificity wars with dark HUD & WebGL) |

### 3. JavaScript Runtime & Package Manager
| Candidate | NFR (30) | Maturity (25) | Fluency (20) | Cost/Exit (15) | Familiarity (10) | Weighted Total | Choice |
|---|---|---|---|---|---|---|---|
| **Node.js (v22/24/25) + npm (`package-lock.json`)** | 5 (1.50) | 5 (1.25) | 5 (1.00) | 5 (0.75) | 5 (0.50) | **5.00** | **CHOSEN** (`ADR-0001`) |
| Bun Runtime + `bun.lock` | 4 (1.20) | 4 (1.00) | 4 (0.80) | 5 (0.75) | 4 (0.40) | 4.15 | Alternative (scripts stay Bun-compatible, Vercel Node native) |

### 4. Formal Verification Kernel & Rubric Engine
| Candidate | NFR (30) | Maturity (25) | Fluency (20) | Cost/Exit (15) | Familiarity (10) | Weighted Total | Choice |
|---|---|---|---|---|---|---|---|
| **Lean 4.35.0 Zero-Mathlib (`[propext, Quot.sound]`)** | 5 (1.50) | 5 (1.25) | 5 (1.00) | 5 (0.75) | 5 (0.50) | **5.00** | **CHOSEN** (`ADR-0003`) |
| Lean 4 + Full Mathlib | 2 (0.60) | 4 (1.00) | 4 (0.80) | 4 (0.60) | 5 (0.50) | 3.50 | Rejected (violates zero-Mathlib TCB minimalism) |

### 5. Deployment Target (`P4.06`, `D01`–`D17`)
| Candidate | NFR (30) | Maturity (25) | Fluency (20) | Cost/Exit (15) | Familiarity (10) | Weighted Total | Choice |
|---|---|---|---|---|---|---|---|
| **Vercel (`D02`, `Root Directory = web`)** | 5 (1.50) | 5 (1.25) | 5 (1.00) | 4 (0.60) | 5 (0.50) | **4.85** | **CHOSEN** (`ADR-0001`) |
| Cloudflare Pages + Workers (`D03`) | 4 (1.20) | 4 (1.00) | 4 (0.80) | 5 (0.75) | 3 (0.30) | 4.05 | Backup exit path |
| GitHub Pages (`D01`) | 2 (0.60) | 5 (1.25) | 5 (1.00) | 5 (0.75) | 5 (0.50) | 4.10 | Static emergency fallback only (no Route Handlers) |

## Build-vs-Buy & Exit Paths (`P4.04`, `P4.G2`)

| Capability | Decision | Provider / Component | Pricing Cap | Documented Exit Path (`P4.G2`) |
|---|---|---|---|---|
| **Web Hosting & CDN** | Buy (`$0–$20/mo`) | Vercel (`D02`) | `$0` Hobby / `$20/mo` Pro | Standard Next.js `web/` runs unmodified on Cloudflare Workers/OpenNext, Node container (`D06`), or `output: 'export'` on GitHub Pages (`D01`). |
| **DNS & Domain Registrar** | Buy (`~$20/yr`) | Squarespace Domains | `~$20/yr` | Standard EPP transfer code to Cloudflare Registrar / Porkbun with identical `A`/`CNAME` zone export. |
| **3D / Chart / Math Rendering** | Open-Source Libs | Three.js + ECharts + KaTeX (`MIT` / `Apache-2.0`) | `$0` | SVG fallback (`LatticeFallbackSvg`) already ships in repo; ECharts swaps via isolated wrapper components. |
| **ORMEC Scoring & Forensic Pipeline** | **Build** | `lean/` + `scripts/` + `web/src/lib/scoring.ts` | `$0` | Core differentiator; 100% open source and locally verifiable. |
| **Auth / Database / Analytics** | **Excluded** | None (`Non-Goal`) | `$0` | Zero state to migrate or maintain. |
