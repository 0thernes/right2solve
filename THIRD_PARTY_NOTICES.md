# Third-Party Notices

This repository (`0thernes/right2solve`, authored by Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`) uses or references the following third-party software, fonts, formal corpora, and public audit targets.

## Software & Tooling Dependencies

| Component | License | Role |
|---|---|---|
| Next.js (`next`) | MIT | App Router SSR/ISR web framework and API Route Handlers (`web/`) |
| React (`react`, `react-dom`) | MIT | Declarative UI runtime (`web/`) |
| Three.js (`three`, `@react-three/fiber`, `@react-three/drei`) | MIT | Lazy-loaded 3D verification lattice (`web/`) |
| Apache ECharts (`echarts`) | Apache-2.0 | Interactive score, scatter, waterfall, and velocity charts (`web/`) |
| KaTeX (`katex`) | MIT | Self-hosted compile-time TeX formula rendering (`web/`) |
| Tailwind CSS (`tailwindcss`, `@tailwindcss/postcss`) | MIT | Utility CSS v4 styling pipeline (`web/`) |
| Zod (`zod`) | MIT | Strict runtime request/response schema validation (`web/`) |
| Lucide React (`lucide-react`) | ISC | Vector HUD iconography (`web/`) |
| TypeScript (`typescript`), Vitest (`vitest`), Playwright (`@playwright/test`) | Apache-2.0 / MIT | Type checking, unit/property testing, and E2E browser verification (`web/`) |
| Lean 4.35.0 (`leanprover/lean4:v4.35.0`) | Apache-2.0 | Machine-checked zero-Mathlib kernel proofs (`lean/`) |
| Python 3 (`python3`), PyYAML, `jsonschema`, `pytest`, `matplotlib` | PSF-2.0 / MIT | Dataset compilation, exact rational oracle, validation, and paper figures (`scripts/`, `tests/`) |
| Tectonic (`tectonic`) | MIT | Reproducible XeTeX/AMS-LaTeX PDF compiler (`paper/`) |

## Referenced Formal Benchmarks & Public Audit Targets

| Resource | Attribution / License | Role |
|---|---|---|
| [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) | Apache-2.0 (Google DeepMind) | Upstream formal-statement fidelity and Palomar Comparator benchmark context |
| [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) | Public GitHub repository (see upstream repo for current license terms) | Public proof-mill corpus, review ledgers (`open_review.json`), and verification scripts cited in the Rule R7 audit |
| `https://lefttosolve.com` & `https://wiki.lefttosolve.com` | Public web endpoints | Targets of strictly passive, rate-limited public HTTP GET/HEAD telemetry and header inspection |
