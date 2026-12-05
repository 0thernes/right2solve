# Threat Model (`docs/threat-model.md`)

- **Date:** 2026-12-05
- **Scope:** `right2solve.com` Next.js 16 platform (`web/`), `/api/*` handlers, passive live probes, build pipeline (`scripts/`, `lean/`, `paper/`), and CI/CD supply chain, aligned with **STRIDE** and **OWASP ASVS Level 2** (`P3.04`, `B36`).

## Assets

1. **Cryptographic & Numerical Integrity:** Bit-exact parity between `data/*.json`, Lean 4.35.0 proofs, Python oracle, TypeScript scoring engine, and frozen AMS-LaTeX PDF.
2. **Site Availability & Tail Latency:** Public uptime under Vercel Hobby/Pro limits without upstream `lefttosolve.com` outages cascading into HTTP `500` errors.
3. **Maintainer Credentials & Signing Surface:** GitHub, Vercel, and Squarespace DNS sessions (strictly external/interactive; zero secrets in repo or runtime).
4. **Domain Reputation & Passive Audit Ethics:** Zero active scanning, zero exploitable PoCs, zero XSS or CSP bypasses on `right2solve.com`.

## Trust Boundaries

1. **Client Browser ↔ Edge/App (`web/`):** Query parameters (`?mode=`, `?page=`, `?limit=`, `?q=`, `?class=`, `?domain=`), URL fragments, WebGL rendering.
2. **Serverless Route Handler ↔ External Allowlisted Origins:** Outbound passive HTTP GET (`lefttosolve.com/`, `lefttosolve.com/countries`, `raw.githubusercontent.com/0thernes/0thernes-research-archive/...`).
3. **Build & Publication Pipeline ↔ GitHub / Vercel / Zenodo:** Dependency lockfiles, Lean axioms, GitHub Actions CI, and SHA-256 release artifacts.

## STRIDE Matrix & Mitigations

| Boundary | Threat | STRIDE Category | Mitigation | Verification / Check |
|---|---|---|---|---|
| Client → `/api/solvers`, `/api/audit` | Path traversal, SQLi/XSS reflection, or `limit=999999` memory exhaustion | Tampering / DoS | Strict Zod schema validation (`z.enum`, `z.coerce.number().int().min(1).max(100)`, strict regex on search strings), static `ErrorResponse` returning HTTP `400` with zero unescaped input reflection. | `web/tests/api.test.ts` adversarial query tests |
| Client → UI (`KaTeX`, Three.js, React) | Stored/reflected XSS or unsafe HTML injection | Spoofing / Tampering / EoP | Zero user DB or comments; compile-time-only KaTeX rendering without `dangerouslySetInnerHTML` of user strings; strict CSP (`object-src 'none'`, `base-uri 'self'`, `frame-ancestors 'none'`, `form-action 'none'`, zero `unsafe-eval`). | Playwright console + CSP violation test (`e2e.spec.ts`) |
| Serverless `/api/live-delta` → Upstream HTTP | SSRF via user-supplied URL or DNS rebinding | Tampering / Info Disclosure | Hardcoded constant URL allowlist (zero query-param URL overrides, HTTPS only, `redirect: "error"` or bounded hop validation). | Code review + unit tests verifying allowlist enforcement |
| Upstream `lefttosolve.com` → `/api/live-delta` | Slowloris, 15 MB payload OOM, Cloudflare HTML challenge, or HTTP `500` | Denial of Service | Stream-truncated read (`<= 64 KB`), `AbortSignal.timeout(5000)`, Next.js `revalidate: 600` cache + CDN `s-maxage=600`, deterministic fallback to `data/web_forensics_baseline.json` (`freshness: "pinned_baseline"`). | `web/tests/api.test.ts` failure-injection tests (`AbortError`, `500`, `403`, malformed HTML) |
| Build Pipeline → Lean / Data / PDF | Silent axiom injection (`sorryAx`, `Classical.choice`, `native_decide`) or tampered datasets | Tampering / Repudiation | Zero-Mathlib `autoImplicit = false`, `VerifyAxioms.lean` + `leanchecker --fresh`, live negative tamper test in CI, `data/MANIFEST.sha256` checked by `--verify-only`, DigiCert RFC 3161 `.tsr` + SLSA attestation. | `VerifyAxioms.lean`, tamper CI job, `build_datasets.py --verify-only` |
| Repo / CI → Secrets & Supply Chain | Leaked `.env`, API tokens, or malicious dependency drift | Info Disclosure / Tampering | Zero runtime secrets required (`.env.example`), `.gitignore` excludes `.env*`, `.gitleaks.toml` + `osv-scanner` report-only CI, pinned `package-lock.json` & `lean-toolchain`. | `.gitleaks.toml` scan & `Audit-Repo.ps1` `A24` hygiene check |
| External Origins → Browser | Clickjacking, MIME sniffing, cross-origin XS-Leaks | Spoofing / Info Disclosure | `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `Cross-Origin-Opener-Policy: same-origin`, `Cross-Origin-Resource-Policy: same-origin`, `Permissions-Policy` deny-all, HSTS `preload`. | Playwright response-header assertion on all routes |
