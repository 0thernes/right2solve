# 0001. Next.js 16 App Router, Node Runtime & Vercel Deploy Target

- **Status:** Accepted
- **Date:** 2026-12-05
- **Decider:** Alexander Stephen Donahue (`0thernes`)

## Context

`right2solve.com` must deliver full SSR HTML (JSON-LD, `rel="canonical"`, dynamic metadata, `/sitemap.xml`, `/robots.txt`), strict A+ HTTP response headers (`CSP`, `HSTS preload`, `COOP`, `CORP`, `XFO: DENY`), seven compact read-only `/api/*` endpoints, interactive Three.js/ECharts/KaTeX client visualization, zero user DB/auth, and instant one-command rollback (`P4.06`, `A36`).

## Decision

Adopt a unified monorepo (`web/`, `lean/`, `paper/`, `data/`, `scripts/`, `docs/`, `api/`) using **Next.js 16 App Router + React 19 + strict ESM TypeScript** running on **Node.js (v22/24/25) + npm (`package-lock.json`)**, deployed to **Vercel (`D02`, `Root Directory = web`)**, with one-command `npx vercel rollback`.

## Alternatives Considered

- **Static Astro + GitHub Actions Cron (`D01`):** Lacks runtime paginated `/api/solvers`, live `/api/live-delta` probes, and unified SSR route handlers.
- **Client-only Vite SPA + External Worker:** Weak initial HTML for scholarly indexing/JSON-LD and splits security header posture across two origins.
- **Bun as Production Runtime:** Scripts stay Bun-compatible, but Node + npm matches Vercel's native runtime and avoids edge-case Node API compatibility issues in Next.js/Playwright tooling.

## Consequences

- Single origin (`https://right2solve.com`) serves both SSR pages and `/api/*` handlers under unified A+ security headers.
- Clear exit path: `web/` runs unmodified on Cloudflare Workers/OpenNext (`D03`), Node container (`D06`), or static export (`D01`).
