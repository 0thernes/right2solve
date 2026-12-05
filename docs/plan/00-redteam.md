# P0 · Red-Team Assumptions (`00-redteam.md`)

Five riskiest assumptions tested against hostile-referee, competitor, and tired-operator viewpoints:

1. **`[feasibility]` Zero-Mathlib, Zero-`Classical.choice` Simplex Proof Over `wC <= 50` May Explode Proof Complexity**
   - *Hostile case:* Quantifying `∀ wA wF wR wC, wA + wF + wR + wC = 100 → wC ≤ 50 → ...` in Lean 4 without Mathlib could require heavy rational/linear-programming tactics or pull in `Classical.choice`.
   - *Cheapest test (<1 day):* Prove deterministic component-wise dominance bounds first (`ASOI`, `FVTAI`, `RSEI` exceed every LTS benchmark leader by verified margins) and combine with exact linear arithmetic (`omega`) over `Nat`, auditing `#print axioms` (`[propext, Quot.sound]` only).

2. **`[value]` Adversaries Dismiss Composite Scoring as "Rigged Weights"**
   - *Hostile case:* A skeptical reader sees `0thernes` winning under `(30, 30, 25, 15)` and concludes the weights were hand-tuned after seeing the data.
   - *Cheapest test (<1 day):* Make the scoring formula 100% entity-blind (zero `if/else` per entity), prove dominance over the entire half-simplex `wC <= 50`, and expose an interactive slider + kernel-checked theorem proving LTS (`jleguina`) strictly wins at `wC = 100`.

3. **`[usability]` Dual-Voice Toggle (`ARENA / BROLY` vs `REFEREE`) Triggers Credibility Backlash or Copy Drift**
   - *Hostile case:* Aggressive "Broly/mogged" phrasing obscures academic seriousness or silently shows different figures in each mode.
   - *Cheapest test (<1 day):* Keep `ARENA` strictly targeted at *architecture and scoring*, never individuals; verify via automated Playwright test that switching `?mode=arena` ↔ `?mode=referee` keeps every KPI number, DOI, SWHID, Lean axiom list, and honest LTS-win table byte-identical.

4. **`[viability]` Live Passive Probes Against `lefttosolve.com` Cause Serverless Timeouts or Rate-Limit Failures**
   - *Hostile case:* `lefttosolve.com/api/stats` takes `~8.86 s` (`3.42 MB`), risking Vercel Hobby `10 s` serverless timeouts or Cloudflare challenges (`wiki.lefttosolve.com`).
   - *Cheapest test (<1 day):* Never call `/api/stats` or `/sitemap.xml` at request time; stream-cap `/` (`64 KB`) and `/countries` (`32 KB`) with a `5,000 ms` abort signal, Next.js Data Cache (`revalidate: 600`), CDN `s-maxage=600`, and deterministic fallback to SHA-256-pinned `data/web_forensics_baseline.json` (pinned in Vitest failure-injection tests).

5. **`[ethics]` Passive Forensic Reporting Crosses Into Exploitable Details or Misattribution**
   - *Hostile case:* Reporting CSP/header/desk-protocol weaknesses provides a recipe for abuse or falsely blames individual open-source contributors.
   - *Cheapest test (<1 day):* Enforce zero weaponized exploit PoCs, zero `/api/desk/` or `/api/verdict` requests, anonymized rank handles `#26..#1237`, explicit attribution of clean `0.0%`-defect researchers (`tatashbar`, `coracle-us`), and concrete remediation pairs for every `hole`.
