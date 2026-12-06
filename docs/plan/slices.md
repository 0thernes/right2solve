# P6 · Vertical Delivery Slices (`slices.md`)

Vertical slices map 1-to-1 to the 9-task trunk-based implementation plan (`docs/superpowers/plans/2026-12-04-right2solve-platform.md`), each ending in a verified commit on `main`.

| Slice / Task | Summary | Journeys & Criteria Covered | Status |
|---|---|---|---|
| **Slice 1 (Task 1)** | Repo initialization, Build Standard v1.2.0 core, Build Pipeline Models v1.1.1 artifacts, `api/openapi.yaml`, patched `Audit-Repo.ps1` | Standards & contract foundation (`P0`–`P5`, `B04`, `B36`, `B41`–`B43`) | **Done** (`b49b412`, `f11de0e`) |
| **Slice 2 (Task 2)** | Passive HTTP/TLS forensic snapshot (`capture_web_forensics.py`), deterministic dataset compiler (`build_datasets.py --verify-only`), Python `Fraction` exact oracle (`verify_scoring_oracle.py`), `pytest` | `J2`, `J4`, `C02`–`C06`, `B06`, `B10`–`B12`, `B39` | **Done** (`9c586eb`) |
| **Slice 3 (Task 3)** | Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 library (`Right2SolveScoring`), Palomar `comparator.json`, `leanchecker --fresh`, live `sorry` tamper test | `J1`, `J5`, `C01`–`C04`, `B22`, `B24` | **Done** (`6e5be7b`, `b5b0ffb`) |
| **Slice 4 (Task 4)** | Next.js 16 core (`web/`), strict TS scoring parity, A+ security headers, 7 `/api/*` handlers, Vitest property/contract/failure-injection suites | `J1`, `J2`, `J4`, `C07`–`C09`, `A37`, `B09`, `B18`, `B21` | **Done** (`ad7fca1`, `6c927e0`) |
| **Slice 5 (Task 5)** | Cyber-crimson design tokens (`globals.css`), Three.js 3D lattice + reduced-motion SVG fallback, ECharts suite, Dual-Voice context, Rule R7 War Room, KaTeX | `J1`, `J3`, `J4`, `A38`, `C10`, `C11` | **Done** (`9d8979a`, `aea46d8`) |
| **Slice 6 (Task 6)** | All 7 App Router routes (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`) + Playwright E2E (0-404, CSP, headers, `375px` mobile, Dual-Voice parity) | `J1`–`J5`, `C07`–`C11`, `A05` | **Done** (`747b921`, `6317c69`) |
| **Slice 7 (Task 7)** | High-DPI publication figures, Tectonic AMS-LaTeX white paper (`0.00 pt` hboxes), visual page-by-page review, clean-room `arxiv_submission.tar.gz` | `J5`, `C12` | **Done** (`f38b1f6`, `b5d7fd8`) |
| **Slice 8 (Task 8)** | Informational `.github/workflows/ci.yml` (6-kernel + web + python + paper + SLSA), close `CLAIMS.md`, `CHECKSUMS.sha256` / `MANIFEST.sha256` + DigiCert RFC 3161 `.tsr` | `A10`, `A25`, `B01`–`B45`, `C01`–`C12` | **Done** (`dc99a2a` + review fix follow-up) |
| **Slice 9 (Task 9)** | GitHub push & `v1.0.0` release, SWHID snapshot, Vercel deploy + `P8.10` rollback drill, Squarespace DNS cutover (`right2solve.com`), `0thernes-research-archive` sync | `A11`, `A19`, `A27`, `A36`, `P8`–`P10` | Pending public release |
