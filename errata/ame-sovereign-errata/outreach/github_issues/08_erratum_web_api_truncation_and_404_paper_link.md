# Web Bug Report: `/api/solved` 9.47 MB Truncation & Broken `/papers` 404 Link on `lefttosolve.com`

- **Target Surface:** `https://lefttosolve.com` (snapshot 2026-12-06)
- **Affected Endpoints:** `https://lefttosolve.com/api/solved` and `https://lefttosolve.com/papers`
- **Audit Taxonomy Class:** `error` (`/api/solved` invalid truncated JSON) & `hole` (`/papers` 404 link)

## Findings
1. **Truncated JSON on `/api/solved`:** Fetching `https://lefttosolve.com/api/solved` truncates mid-payload at exactly `9,474,048` bytes (likely hitting a serverless/CDN response-size or timeout ceiling), causing `json.loads()` to fail for downstream auditors and tools.
2. **Broken Link on `/papers`:** The public papers page links to `opg-alexas-conjecture-on-primality` (credit `@shc261392`, PR #67053), which returns HTTP 404.

## Constructive Proposal
1. Paginate `/api/solved` (e.g., `?limit=1000&offset=...`) or serve a static pre-compressed `.json.gz` snapshot from CDN/R2.
2. Add a lightweight link-check CI step against `/papers` targets before deploying.
