# Deployment Guide (`docs/deploy.md`)

Deployment procedure for `0thernes/right2solve` (`D02` Vercel, `Root Directory = web`, zero gating CI rules per `R1`–`R3` and `R9`).

## Environments (`P8.03`)

| Environment | Purpose | URL | Update Method |
|---|---|---|---|
| **Local Dev** | Interactive development, Vitest, Playwright, Lean & Tectonic verification | `http://localhost:3000` | `cd web && npm run dev` (or `LTS_PROBE_DISABLED=1 npm run build && npm run start`) |
| **Preview** | Immutable pre-promotion build check on Vercel | `https://right2solve-*.vercel.app` (pending public release) | `cd web && npx vercel` (without `--prod`) |
| **Production** | Live public platform behind custom domain & A+ headers | `https://right2solve.com` & `https://www.right2solve.com` (pending public release) | `cd web && npx vercel --prod` (or promote verified preview build) |

## Build-Once Promotion Flow (`P8.02`, `P8.04`)

1. Run local pre-deploy verification:
   - `python3 scripts/build_datasets.py --verify-only && python3 scripts/verify_scoring_oracle.py && python3 scripts/check_readme_axioms.py`
   - `cd web && npm run typecheck && npm run lint && npm test && LTS_PROBE_DISABLED=1 npm run build && npx playwright test`
   - `sha256sum -c CHECKSUMS.sha256 && cmp -s CHECKSUMS.sha256 MANIFEST.sha256`
2. Deploy immutable preview build (interactive CLI auth by owner — never store tokens in repo):
   ```bash
   cd web && npx vercel
   ```
3. Verify preview URL routes (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`), `/paper/Donahue_2026_right2solve_forensic_audit.pdf`, `/api/health`, `/api/live-delta`, and HTTP security headers (`Strict-Transport-Security`, `Content-Security-Policy`, `X-Frame-Options: DENY`, `Cross-Origin-Opener-Policy`, `Cross-Origin-Resource-Policy`).
4. Promote verified build to production:
   ```bash
   cd web && npx vercel --prod
   ```
5. Custom domain (`right2solve.com` & `www.right2solve.com`): configured in Vercel Domains and Squarespace DNS (`A` + `CNAME` records) at public release.

## One-Command Rollback & Drill Log (`A36`, `P8.10`)

Instant production rollback without git revert or CI wait:

```bash
cd web && npx vercel rollback
```

- **Rollback Drill Record (Pending Public Release):** Live preview URL, production deployment ID, and executed `vercel rollback` -> re-promote verification transcript will be appended here upon public Vercel deployment.
- **Software Heritage Snapshot ID:** Pending public GitHub push and SWH Save Code Now archival.
