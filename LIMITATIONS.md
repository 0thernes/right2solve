# Limitations, Epistemic Boundaries & Real-vs-Metaphor (`LIMITATIONS.md`)

## 1. Epistemic Boundaries

- **Independent scientific & forensic audit — not peer reviewed:** `right2solve.com`, its Lean 4.35.0 formalizations, and the accompanying AMS-LaTeX white paper are solo independent research outputs by Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`) with disclosed AI engineering assistance. Neither side of the comparison (`0thernes` or `lefttosolve.com`) has completed external journal peer review for these benchmark findings.
- **0 / 2,000 Mega-Atlas grand problems retired:** Neither `0thernes` nor the audited `lefttosolve.com` corpus retires any of the `2,000` grand open problems in `unsolved-problems-mega-atlas` (`0 / 2,000`; `0 / 1,900` in earlier snapshots), and both stand at `0` Clay Millennium Prizes.
- **Where `lefttosolve.com` / `open-math-agents` wins (disclosed equally in both voice modes):**
  1. **Raw 9-day OEIS/MO PR & catalog throughput:** `35,558` PRs / `954,140` official points in a compact sprint window (`#1 jleguina` beats `0thernes` cleanly on pure `RCTI` when weight `w_C = 100` — proved constructively in Lean!).
  2. **Open-crowd scale:** `5,705` contributing accounts across the public repository vs solo operation here.
  3. **Confirmed Erdős problem variants:** `11` confirmed Erdős variants on the LTS side.
  4. **`wiki.lefttosolve.com` security header posture:** The `wiki` subdomain enforces a strict 10-directive CSP and `X-Frame-Options: DENY` (contrasting with the flagship `lefttosolve.com` shell).
- **Passive telemetry snapshot boundaries:** Serverless runtime fetch cannot inspect raw TLS socket ciphers directly, and `lefttosolve.com/api/stats` (`~3.42 MB` / `~8.86 s`) and `/sitemap.xml` (`~4.41 MB`) are too slow/heavy to proxy synchronously on every request. Therefore, socket-level TLS and heavy-payload observations live in a cryptographically SHA-256-pinned offline snapshot (`data/web_forensics_baseline.json`) stamped with capture UTC time, while `/api/live-delta` performs lightweight stream-capped passive HTTP GET/HEAD checks and cleanly falls back to the pinned baseline on upstream timeout or challenge pages.
- **Pre-release status (Task 1):** At the current repository initialization commit, the formal Lean library, Python oracle, Next.js application, and compiled AMS-LaTeX PDF are planned in Tasks 2–8; all headline quantitative claims in `CLAIMS.md` remain explicitly marked `unverified` until those verification runs pass.

## 2. Real vs. Metaphor

- **"Entity-Blind" / "Kernel-Proved Dominance":** Literally means one pure integer/rational Lean 4.35.0 function (`ormec1000`) evaluated with zero `if/else` entity branching over raw nonnegative integer counts (`EntityMetrics`), proving `ormec1000` dominance whenever speed weight `w_C <= 50` and explicitly proving LTS dominance when `w_C = 100`. It does *not* claim Lean proves the composite weights `(30, 30, 25, 15)` are uniquely "correct" in a philosophical sense.
- **"Arena / Broly Mode" vs. "Fields / Referee Mode":** Strictly a UI copy/framing toggle targeting platform architecture and scoring defects. All underlying numbers, DOIs, SWHIDs, Lean `#print axioms` receipts, and honest-loss tables are identical in both modes.
- **"Forensic Audit" / "War Room":** Strictly passive observation of public HTTP GET/HEAD responses, public DNS/TLS handshakes, and public GitHub commit/file metadata—never active penetration testing, fuzzing, or unauthorized access.
