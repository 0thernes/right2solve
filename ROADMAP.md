# Roadmap

## Completed (Task 1 — Phase P5 Baseline)
- Initialized trunk-based `main` repository (`0thernes/right2solve`) to Build Standard v1.2.0 and Build Pipeline Models v1.1.1.
- Authored dual open licensing (`Apache-2.0` + `CC-BY-4.0`), `CITATION.cff`, `.zenodo.json`, `SECURITY.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CLAIMS.md` (`C01`–`C12` seeded `unverified`), `repo.yaml`, planning artifacts (`docs/plan/*`), architecture/threat/cost/verification docs, ADRs `0001`–`0004`, and `api/openapi.yaml`.

## Planned (Tasks 2–9)
- **Task 2:** Passive HTTP/TLS forensic snapshot capture (`scripts/capture_web_forensics.py`), deterministic dataset compiler (`scripts/build_datasets.py --verify-only`), exact Python `fractions.Fraction` oracle (`scripts/verify_scoring_oracle.py`), and `pytest` verification.
- **Task 3:** Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization (`lean/Right2SolveScoring`), Palomar `comparator.json`, `leanchecker --fresh`, and live negative tamper check.
- **Tasks 4–6:** Next.js 16 App Router platform (`web/`), strict TypeScript scoring engine parity, A+ CSP/HSTS/COOP/CORP headers, 7 `/api/*` Route Handlers with budget/failure-injection/Zod tests, Three.js 3D crimson lattice + ECharts suite, Dual-Voice switcher (`arena` / `referee`), and Playwright E2E across all 7 routes.
- **Task 7:** Publication-grade Tectonic AMS-LaTeX white paper (`paper/`, `dist/Donahue_2026_right2solve_forensic_audit.pdf`) and clean-room verified `dist/arxiv_submission.tar.gz`.
- **Tasks 8–9:** Informational CI (`.github/workflows/ci.yml`), closing `CLAIMS.md`, RFC 3161/OTS stamps, GitHub Release `v1.0.0`, Vercel production deploy + rollback drill, Squarespace DNS cutover (`right2solve.com`), and registration in `0thernes-research-archive`.

## Not Planned
- User accounts, cookies, authentication flows, relational databases, or third-party behavioral analytics.
- Active security scanning, fuzzing, or high-rate scraping against external servers.
- Gating CI, branch protection, PR templates, Dependabot auto-PRs, or unformed LLC legal filings.
