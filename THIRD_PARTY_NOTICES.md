# Third-Party Notices

This repository (`0thernes/right2solve`, authored by Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`) uses, vendors, or references the following third-party software, self-hosted fonts, formal corpora, and public audit targets.

## Software & Tooling Dependencies

| Component | Version | License | Role |
|---|---|---|---|
| Next.js (`next`) | `16.5.0` | MIT | App Router SSR/ISR web framework and API Route Handlers (`web/`) |
| React (`react`, `react-dom`) | `19.3.1` | MIT | Declarative UI runtime (`web/`) |
| Three.js (`three`, `@react-three/fiber`, `@react-three/drei`) | `0.187.0` / `9.8.2` / `10.7.9` | MIT | Lazy-loaded 3D verification lattice (`web/`) |
| Apache ECharts (`echarts`) | `6.1.0` | Apache-2.0 | Interactive score, scatter, waterfall, and velocity charts (`web/`) |
| KaTeX (`katex`) | `0.19.1` | MIT | Self-hosted compile-time TeX formula rendering (`web/`) |
| Tailwind CSS (`tailwindcss`, `@tailwindcss/postcss`) | `4.3.5` | MIT | Utility CSS v4 styling pipeline (`web/`) |
| Zod (`zod`) | `4.6.7` | MIT | Strict runtime request/response schema validation (`web/`) |
| Lucide React (`lucide-react`) | `1.88.0` | ISC | Vector HUD iconography (`web/`) |
| TypeScript (`typescript`) | `5.9.3` | Apache-2.0 | Strict static type checking (`web/`) |
| ESLint (`eslint`, `eslint-config-next`) | `9.39.5` / `16.5.0` | MIT | Static code linting (`web/`) |
| Vitest (`vitest`) | `4.1.12` | MIT | Unit, property, contract, and failure-injection tests (`web/`) |
| Playwright (`@playwright/test`) | `1.65.2` | Apache-2.0 | Headless Chromium E2E, header, CSP, mobile, and visual tests (`web/`) |
| Lean 4 (`leanprover/lean4:v4.35.0`) | `4.35.0` | Apache-2.0 | Machine-checked zero-Mathlib kernel proofs and bundled checkers (`lean/`) |
| Python 3 (`python3`), PyYAML, `jsonschema`, `pytest`, `matplotlib`, `numpy` | `3.13` / `3.12` | PSF-2.0 / MIT / BSD-3-Clause / PSF-compatible | Dataset compilation, exact rational oracle, schema validation, tests, and paper figures (`scripts/`, `tests/`) |
| Tectonic (`tectonic`) | `0.17.0` | MIT | Reproducible XeTeX/AMS-LaTeX PDF compiler (`paper/`) |
| OpenSSL (`openssl`) | `3.5.9` | Apache-2.0 | RFC 3161 TSA timestamp query generation and reply verification (`MANIFEST.sha256.tsr`) |

## Vendored Web Fonts (Self-Hosted via `next/font/local`)

All typography is bundled locally under `web/src/app/fonts/` (`web/src/app/fonts/OFL-ATTRIBUTION.txt`) with zero runtime calls to external font CDNs (`font-src 'self'`):

| Font Family | Vendored Files (`web/src/app/fonts/`) | License | Role |
|---|---|---|---|
| **Space Grotesk** (Florian Karsten) | `space-grotesk-latin.woff2`, `space-grotesk-latin-ext.woff2` | SIL Open Font License 1.1 (`OFL-1.1`) | Display and section headings |
| **Inter** (Rasmus Andersson) | `inter-latin.woff2`, `inter-latin-ext.woff2` | SIL Open Font License 1.1 (`OFL-1.1`) | Primary UI and body typography |
| **JetBrains Mono** (JetBrains s.r.o.) | `jetbrains-mono-latin.woff2`, `jetbrains-mono-latin-ext.woff2` | SIL Open Font License 1.1 (`OFL-1.1`) | Tabular KPIs, Lean `#print axioms`, SHA-256 digests, and CLI commands |

## Referenced Formal Benchmarks & Public Audit Targets

| Resource | Attribution / License | Role |
|---|---|---|
| [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) | Apache-2.0 (Google DeepMind) | Upstream formal-statement fidelity and Palomar Comparator benchmark context |
| [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) | Public GitHub repository (see upstream repo for current license terms) | Public proof-mill corpus, review ledgers (`open_review.json`), and verification scripts cited in the Rule R7 audit |
| `https://lefttosolve.com` & `https://wiki.lefttosolve.com` | Public web endpoints | Targets of strictly passive, rate-limited public HTTP GET/HEAD telemetry and header inspection |
