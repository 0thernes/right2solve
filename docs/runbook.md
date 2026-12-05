# Operations & Incident Runbook (`docs/runbook.md`)

Solo-operator incident response runbook (`P10.03`, `A36`) for `right2solve.com`.

## 1. Quick Health Diagnostics

```bash
curl -sS -I https://right2solve.com/api/health
curl -sS https://right2solve.com/api/health
curl -sS https://right2solve.com/api/live-delta
```

Expected healthy `/api/health` output: HTTP `200`, `< 1 KB` JSON with `"status": "ok"`, `"dataset_sha256_ok": true`, and Grade A+ security headers.

## 2. Immediate Mitigation & Kill Switches (`P8.08`, `P10.03`)

| Incident | Symptom | Kill Switch / Mitigation |
|---|---|---|
| **Broken Production Deploy** | 5xx errors, broken hydration, CSP regression, or missing asset | Execute instant rollback (`just rollback` or `cd web && npx vercel rollback`) reverting production alias to the previous verified immutable deployment. |
| **Upstream LTS Probe Storm / Latency Spike** | `/api/live-delta` or `/api/web-forensics` latency rising toward timeout | Built-in `5,000 ms` abort signal + `revalidate: 600` automatically isolates upstream stalls into `freshness: "pinned_baseline"` HTTP `200`. To hard-disable live outbound fetches immediately without redeploying code, set `LTS_PROBE_DISABLED=1` (or timeout `0`) in Vercel Production Environment Variables and redeploy. |
| **3D WebGL Rendering Regression** | Client browser crash or mobile frame drops | Built-in `prefers-reduced-motion` / WebGL fallback (`LatticeFallbackSvg`) renders automatically on context failure; fallback mode can also be forced cleanly in one commit to `main`. |
| **DNS / Custom Domain Cutover Issue** | TLS mismatch or NXDOMAIN on `right2solve.com` | Revert Squarespace DNS `A`/`CNAME` records to previous verified values or point traffic temporarily to the Vercel `.vercel.app` alias while re-issuing Let's Encrypt certificate via Vercel Domains. |

## 3. Escalation & Postmortem

- **Owner:** Alexander Stephen Donahue (`0_0@0thernes.art`)
- Log any user-visible outage under `docs/ops/postmortems/YYYY-MM-DD-<title>.md` and add a corresponding regression test (`B07`) before closing.
