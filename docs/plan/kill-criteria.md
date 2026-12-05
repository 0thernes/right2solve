# P0 · Pre-Registered Kill & Pivot Criteria (`kill-criteria.md`)

Pre-committed stop/pivot conditions (`P0.07`, Build Standard `B32` / `B42`) evaluated before launch and on scheduled review dates:

| ID | Condition (Measurable Threshold) | Target Date | Action if Triggered |
|---|---|---|---|
| KC-01 | Lean 4.35.0 `Right2SolveScoring` simplex proof fails to compile without Mathlib and without `Classical.choice` (e.g., introduces `sorryAx` or `Classical.choice` into exported dominance theorems). | 2026-12-06 | **Pivot scope:** Replace symbolic simplex quantifier with verified finite rational corner-vertex proof + exact Python `Fraction` exhaustive certificate, and downgrade `C01` wording immediately. |
| KC-02 | Any production Next.js App Router route (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`) fails strict CSP without `unsafe-eval`, emits `>= 1` console error, or fails `/api/live-delta` `< 6,000 ms` budget under upstream failure injection. | 2026-12-08 | **Pivot architecture:** Strip failing client-side shader/runtime feature to static SVG + pre-rendered SSG JSON until strict CSP and latency budgets pass. |
| KC-03 | Clean-clone reproduction (`build_datasets.py --verify-only`, `lake build`, `npm test`, Tectonic PDF) fails on external Linux runner (`ubuntu-latest`) or uncovers any unresolvable numerical discrepancy (`>= 1` tenth) between Lean, Python, and TypeScript. | 2026-12-09 | **Stop launch (`HALT`):** Freeze deployment and block `v1.0.0` release tag until parity and cross-platform determinism return to `0` discrepancies. |
| KC-04 | Hosting cost exceeds `$20/month` ceiling or Squarespace/Vercel DNS cutover fails TLS 1.3 validation across `right2solve.com` and `www.right2solve.com`. | 2026-12-11 | **Pivot deploy target:** Serve static-exported bundle + pre-built JSON snapshots on GitHub Pages (`D01`) or Cloudflare Pages (`D03`) while retaining identical Lean & PDF artifacts. |
