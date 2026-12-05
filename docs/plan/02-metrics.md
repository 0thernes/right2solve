# P2 · Success Metrics & Guardrails (`02-metrics.md`)

- **Review Date:** **2026-12-12** (post-launch Week-1 operational review; zero third-party analytics trackers used — all web metrics derived from automated CI, Vercel runtime observability, and clean-clone verification runs).

## North Star Metric

- **Clean-Clone Verification Pass Rate (`CCVPR`):** Percentage of `CLAIMS.md` rows (`C01`–`C12`) simultaneously verified end-to-end from a clean clone (`build_datasets.py --verify-only` + Lean 4.35.0 + TypeScript Vitest/Playwright + Tectonic PDF + live `https://right2solve.com` HTTP/header checks).
  - **Target:** `12 / 12` (`100%`) verified by `2026-12-10` without weakening any check (`AI13`).

## Input Metrics

1. **Lean Kernel & Axiom Purity:** `0` `Mathlib` imports, `0` `Classical.choice` axioms (`[propext, Quot.sound]` only), `0` compiler warnings (`--wfail`), `100%` parity with Python `Fraction` and TS integer engine.
2. **Route & Header Integrity:** `7 / 7` routes + `7 / 7` `/api/*` + `5 / 5` machine discovery files (`/robots.txt`, `/sitemap.xml`, `/llms.txt`, `/openapi.json`, `/.well-known/security.txt`) returning HTTP `200`, `0` broken links, `0` CSP console errors.
3. **Manuscript Typesetting Precision:** `0` undefined citations/references and `0.00 pt` overfull/underfull hboxes in `dist/Donahue_2026_right2solve_forensic_audit.pdf`.

## Guardrail Metrics

1. **API Payload Ceilings (`A37`):** Zero `/api/*` responses exceeding their byte budget (`/api/health < 1 KB`, `/api/scorecard < 45 KB`, `/api/solvers < 25 KB`/page, etc.).
2. **Tail Latency under Failure:** `/api/live-delta` p99 response time `< 6,000 ms` even when `lefttosolve.com` times out or returns `500`/`403`.
3. **Cost Ceiling:** Monthly recurring cloud expenditure `<= $20/mo` (`$0/mo` on Vercel Hobby + `~$20/yr` domain).
4. **Epistemic & Legal Hygiene:** `0` occurrences of any unformed LLC assertion, `0` unverified claims presented as verified (`CLAIMS.md`), and `100%` equality of LTS-win disclosures across both voice modes.
