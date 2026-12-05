# 0004. Hybrid Stream-Capped Live Probes + Pinned Heavy Snapshot

- **Status:** Accepted
- **Date:** 2026-12-05
- **Decider:** Alexander Stephen Donahue (`0thernes`)

## Context

Passive telemetry measurements show `lefttosolve.com/api/stats` takes `~8.86 s` (`~3.42 MB`), `/sitemap.xml` is `~4.41 MB`, `wiki.lefttosolve.com` uses Cloudflare bot filtering, and serverless Node `fetch()` cannot inspect raw TLS socket cipher suites directly. Proxying those heavy paths at request time would reproduce the exact `8.8 s` TTFB / timeout failure mode we audit.

## Decision

Split passive forensics into two explicit layers:
1. **Lightweight Live Probes (`/api/live-delta`, `/api/web-forensics`, Next.js `revalidate: 600` + CDN `s-maxage=600, stale-while-revalidate=3600`):** Hardcoded HTTPS-only allowlist (`https://lefttosolve.com/`, `https://lefttosolve.com/countries`, `https://raw.githubusercontent.com/0thernes/0thernes-research-archive/main/registry/PAPERS.json`) with `5,000 ms` abort timeouts and stream byte caps (`<= 64 KB` / `<= 32 KB`). Any upstream error, timeout, or challenge cleanly degrades to HTTP `200` with `freshness: "pinned_baseline"`.
2. **Pinned Heavy / Socket-Level Snapshot (`data/web_forensics_baseline.json`):** Generated offline via `scripts/capture_web_forensics.py` (using Python `ssl` for TLS 1.3 inspection and full payload measurement), SHA-256-locked, and explicitly tagged `freshness: "pinned_snapshot"` with capture UTC timestamp.

## Alternatives Considered

- **Synchronous Proxy of `/api/stats` (`3.42 MB`):** Exceeds API byte budgets (`A37`), triggers serverless timeouts, and amplifies load on an external third-party origin.
- **Pure Static Snapshot Only:** Loses live detection of `/countries` 404 regression or paper-count updates.

## Consequences

- `/api/live-delta` responds under `15 KB` and `< 6,000 ms` even during complete upstream outage.
- Zero SSRF surface (no user-supplied URLs) and strictly polite, low-frequency passive HTTP GETs.
