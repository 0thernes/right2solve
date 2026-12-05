# Deployment Guide (`docs/deploy.md`)

Deployment procedure for `0thernes/right2solve` (`D02` Vercel, `Root Directory = web`, zero gating CI rules per `R1`–`R3` and `R9`).

## Environments (`P8.03`)

| Environment | Purpose | URL | Update Method |
|---|---|---|---|
| **Local Dev** | Interactive development, Vitest, Playwright, Lean & Tectonic verification | `http://localhost:3000` | `cd web && npm run dev` (or `npm run build && npm run start`) |
| **Preview** | Immutable pre-promotion build check on Vercel | `https://right2solve-*.vercel.app` (recorded in Task 9) | `cd web && npx vercel` (without `--prod`) |
| **Production** | Live public platform behind custom domain & A+ headers | `https://right2solve.com` & `https://www.right2solve.com` | `cd web && npx vercel --prod` (or promote verified preview build) |

## Build-Once Promotion Flow (`P8.02`, `P8.04`)

1. Run local pre-deploy verification:
   - `python3 scripts/build_datasets.py --verify-only`
   - `cd web && npx tsc --noEmit && npm test && npm run build && npx playwright test`
2. Deploy immutable preview build (interactive CLI auth by owner — never store tokens in repo):
   ```bash
   cd web && npx vercel
   ```
3. Verify preview URL routes (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`), `/api/health`, `/api/live-delta`, and HTTP security headers (`Strict-Transport-Security`, `Content-Security-Policy`, `X-Frame-Options: DENY`).
4. Promote verified build to production:
   ```bash
   cd web && npx vercel --prod
   ```
5. Custom domain (`right2solve.com` & `www.right2solve.com`): configured in Vercel Domains and Squarespace DNS (`A` + `CNAME` records, Task 9).

## One-Command Rollback & Drill Log (`A36`, `P8.10`)

Instant production rollback without git revert or CI wait:

```bash
cd web && npx vercel rollback
```

- **Rollback Drill Record (Task 9 Pending):** Live preview URL, production deployment ID, and executed `vercel rollback` -> re-promote verification transcript will be appended here upon Task 9 execution.
- **Software Heritage Snapshot ID:** Pending Task 9 GitHub push and SWH Save Code Now execution.
