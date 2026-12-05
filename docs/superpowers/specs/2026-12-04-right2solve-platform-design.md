# `right2solve.com` (`0thernes/right2solve`) — Unified Platform, Formal Verification & White Paper Design Specification (v1.1 — Post Builder-Check)

- **Date:** 2026-12-04 (PT) / 2026-12-05 (UTC)
- **Author & Owner:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID `0009-0006-8168-9648` · `0_0@0thernes.art` · `https://github.com/0thernes`)
- **Brand / Lab Handle:** `0thernes` *(strictly research lab / GitHub handle — NEVER assert `"0thernes LLC"` as a legal affiliation or copyright holder anywhere)*
- **Canonical Domain:** `https://right2solve.com` (purchased via Squarespace Domains; deployed on Vercel)
- **Target GitHub Repository:** `https://github.com/0thernes/right2solve`
- **Local Workspace Root:** `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\RIGHT 2 SOLVE WEBSITE MOGGING`
- **Governing Standards Synthesized (SSD-PUT `I:\`):**
  1. **Build Standard for LLMs v1.2.0** (`I:\All GH Repos\Repo Checklist\build-standard` — Hard Rules `R1`–`R8`, `A01`–`A45`, `B01`–`B45`, 10-class Rule R7 taxonomy)
  2. **Build Pipeline Models v1.1.1** (`I:\All GH Repos\Build Pipeline Models\build-pipeline-models` — Hard Rules `R1`–`R9`, AI Guardrails `AI01`–`AI15`, Phases `P0`–`P11`, Profiles `T01`/`T02`/`T03`, Deploy Target `D02` Vercel, Process Models `M04`/`M14`/`M12`/`M17`/`M21`)
  3. **Defensible Independent AI Research Playbook v1.3** (`I:\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md` — Six-Layer Verification Stack, Statement Fidelity, Provenance, CRediT & AI Disclosure, Gold Standard 43-Point Release Checklist, 10-Pass Review Protocol, Legal Hygiene)
- **Licensing (REUSE/SPDX Dual Open License):**
  - Source code (`web/`, `lean/`, `scripts/`, `.github/`): `Apache-2.0`
  - Manuscripts, PDFs, datasets, documentation (`paper/`, `dist/`, `docs/`, `data/`, `README.md`): `CC-BY-4.0`

---

## 1. Intent & The Why

`right2solve.com` is a solo-operated (`0` user accounts, `0` database, minimal attack surface) flagship scientific benchmarking platform, formal verification repository, and publication-grade AMS-LaTeX white paper built to confront and surpass `lefttosolve.com` (`wiki.lefttosolve.com`, `github.com/lefttosolve2/open-math-agents`) across **two orthogonal battlefields simultaneously**:

1. **Mathematical & Formal Verification Rigor (Nobel / Fields / Turing / Elite-Lab Bar):** Exposing the structural failure modes of single-kernel automated proof mills (`Lean 4.33.1 + Mathlib`, `87.2%` non-confirmed-open leaderboard points, `23.1%` flagged bogus statements, `94.5%` arXiv review failure, `100%` Wikipedia failure, `0` papers, `0` DOIs, `0` ORCIDs, `0` physics solutions) against the unified **2026-12-05 post-publication `0thernes` sovereign corpus** (`40` Tier-I papers, `33` Tier-I + `1` Tier-II = `34` live Zenodo DOIs, `57/57` live SWHIDs, `120` active verified ledger results `R1..R120`, `110` ORCID public works, `227,377+` public Lean 4.35.0 theorems across `51` active public repos, `48/51` zero-Mathlib, `6` independent kernels, `8` polyglot oracle languages, `9` strict external open-problem resolutions & published Mazzotta `198` vs `202` erratum, Palomar `v0.4` registration + active submissions).
2. **Cybersecurity, SRE, DevSecOps & Full-Stack Web Engineering Mastery (Principal SRE / White-Hat Red-Team Bar):** Performing a strictly passive, reproducible, white-hat web/security/SRE forensic audit of `lefttosolve.com` & `wiki.lefttosolve.com` (missing `script-src`/`default-src` CSP on main domain, zero `Permissions-Policy`/COOP/CORP/HSTS preload, missing RFC 9116 `security.txt`, live broken `/countries` 404 nav link with stale `54,351` vs `42,672` HTML `<title>` divergence, `8,861 ms` `/api/stats` TTFB, `15.81 MB` unpaginated `/api/solved`, `4.41 MB` unsharded `sitemap.xml`, zero JSON-LD / zero `rel="canonical"`, `502` auxiliary subdomains, GitHub API `500` commit traversal) and engineering `right2solve.com` as a **living reference counter-architecture** that beats every one of those defects mechanically and verifies its own compliance in CI.

### Voice & Aesthetic Strategy ("Combo A + B Hybrid" — Builder Call #2)
- **Visual Identity:** Pitch-black obsidian (`#050507`, `#0B0B10`, `#12121A`) + raging Broly blood/plasma crimson (`#DC143C`, `#FF1E38`, `#7F0019`, `#FF4D6D`) + bone-white (`#F5F2F0`) and telemetry steel (`#94A3B8`). Clean, razor-sharp, high-contrast cyber-forensic HUD aesthetic—aggressive and badass yet disciplined, legible, responsive, and WCAG AA+ accessible.
- **Dual-Voice Register Switcher (Global Toggle, persisted in URL `?mode=arena|referee` & `localStorage`):**
  - **`ARENA / BROLY MODE` (default):** Fearless, aggressive competitive framing aimed strictly at the **LTS platform, architecture, and broken scoring algorithm** (*"6 KERNELS VS 1 · 87.2% NOISE EXPOSED · SINGLE-KERNEL MILL MOGGED · SKILL ISSUE VERIFIED AT KERNEL LEVEL"*).
  - **`FIELDS / REFEREE MODE`:** Austere Nobel/Fields/Turing/AMS-journal academic framing of the **exact same live data, Lean theorems, GitHub commits, line numbers, DOIs, SWHIDs, and honest limitations**.
- **Attribution & Responsible White-Hat Disclosure Rules (Builder Call #2):**
  - Individual leaderboard rows remain strictly factual in both modes (quoting LTS's own public `/api/solved` and `open_review.json` statuses verbatim, explicitly praising clean researchers such as `tatashbar` and `coracle-us` who hold `0.0%` defect rates).
  - Public **Top-25 official leaderboard handles** plus **named Research/Non-OEIS Top-10 leaders** appear verbatim; the long tail `#26–#1,237` in the interactive scatter explorer uses rank-indexed handles (`solver_#0026..#1237`) with a link to LTS's own public `/api/solved` for raw lookup.
  - All `hole` findings cite publicly observable GitHub paths/lines and passive HTTP response headers paired with concrete mechanical remediations—**zero weaponized exploit PoCs**, zero active probing, zero access-control bypass attempts.
- **Absolute Non-Negotiable Epistemic Rule (Both Modes):** Zero fabricated numbers, zero hidden losses, zero overclaiming. Where LTS wins (raw 9-day OEIS/MO PR throughput, `5,705`-contributor swarm scale, `11` confirmed Erdős variants, `wiki.lefttosolve.com`'s strict CSP & clean UI) or where both sides are at `0` (peer-reviewed journal acceptance, Clay Millennium prizes, `0 / 2,000` grand Mega-Atlas problems retired), **both modes report it prominently and honestly**.

---

## 2. Goals, Non-Goals & Anti-Goals

### Goals
1. **Production Web Platform (`https://right2solve.com` on Vercel):**
   - Full-stack Next.js App Router + strict TypeScript + Tailwind CSS v4 + custom cyber-crimson CSS design system + Three.js (`@react-three/fiber`) 3D interactive verification topology + Apache ECharts/D3 interactive analytics + KaTeX equations.
   - Multi-route App Router architecture (`/`, `/scorecard`, `/audit`, `/explorer`, `/forensics`, `/paper`, `/verify`) with zero 404 internal links.
   - Split, budget-compliant backend endpoints (`/api/health`, `/api/scorecard`, `/api/solvers`, `/api/audit`, `/api/explorer`, `/api/live-delta`, `/api/web-forensics`) with strict Zod validation, hardcoded SSRF-safe allowlist, hybrid lightweight live + pinned heavy snapshot architecture, and deterministic cryptographically verified fallbacks.
   - Grade A+ HTTP security header posture (strict CSP, HSTS `preload`, `Permissions-Policy`, `COOP`, `CORP`, `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `Referrer-Policy`), RFC 9116 `/.well-known/security.txt`, compact `/sitemap.xml`, `/robots.txt`, `/llms.txt`, `/llms-full.txt`, Schema.org JSON-LD, and `rel="canonical"` on every route.
2. **End-to-End Entity-Blind Lean 4.35.0 Formalization (`lean/` — Builder Call #1):**
   - Zero-Mathlib, **100% `Classical.choice`-free** (`[propext, Quot.sound]` or `[]`) Lean 4.35.0 package (`Right2SolveScoring`) with `autoImplicit = false`, `module` headers, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `STATEMENT_FIDELITY.md`, and live negative tamper test.
   - Evaluates **every entity (`0thernes` + all 14 benchmark LTS leaders) through ONE single entity-blind, exact integer/rational rubric from raw verifiable counts** (no `if/else` entity branches, no hand-assigned `RCTI`, no transcendental `log10` floats—uses exact integer `Nat.log2` theorem scaling and exact scaled-integer arithmetic `0..1000` for tenths!).
   - Kernel-proves: sub-index boundedness (`0 ≤ ASOI, FVTAI, RSEI, RCTI ≤ 1000`), `ORMEC` boundedness (`0 ≤ ORMEC ≤ 1000`), monotonicity in every raw metric, strict dominance of unified Dec 5 `0thernes` over every benchmark LTS leader under standard weights `(30, 30, 25, 15)` AND across the entire sensitivity simplex $\{(w_A, w_F, w_R, w_C) \in \mathbb{N}^4 : w_A + w_F + w_R + w_C = 100 \land w_C \le 50\}$, plus exact accounting/conservation identities on the `35,558`-PR / `954,140`-point LTS ledger (`87.2%` non-confirmed-open point share, `23.1%` flagged rate, `94.5%` arXiv failure rate, `100%` Wikipedia failure rate).
   - Independent Python `fractions.Fraction` oracle (`scripts/verify_scoring_oracle.py`) and TypeScript integer engine (`web/src/lib/scoring.ts`) differential-tested (`B10`/`B11`/`B12`) for **bit-exact parity** with Lean 4.35.0!
3. **Publication-Grade AMS-LaTeX White Paper (`paper/`, `dist/`):**
   - Full manuscript (`Donahue_2026_right2solve_forensic_audit.pdf`) compiled via local `C:\Users\Alexa\.local\bin\tectonic.exe`, zero undefined references/citations, zero overfull/underfull hboxes (`0.00 pt`), visually inspected page-by-page via `read_file`, plus clean-room verified `dist/arxiv_submission.tar.gz`, live-verified citations, CRediT + transparent AI disclosure, honest limitations, and Build Standard SHA-256 manifests.
4. **Build Standard v1.2.0 & Build Pipeline Models v1.1.1 Repository (`github.com/0thernes/right2solve`):**
   - All applicable `A01`–`A45` and `B01`–`B45` items recorded in `repo.yaml` (validated against `repo-standard.schema.json`), `Audit-Repo.ps1` passing, informational GitHub Actions CI (`web` + `lean` 6-kernel/axiom/tamper + `python` oracle/pytest + `paper` Tectonic + SLSA provenance), RFC 3161 `.tsr` + Bitcoin `.ots`, Software Heritage SWHID request, and registration in `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\0thernes-research-archive`.
5. **Production Deployment & Custom Domain Cutover:**
   - Deployed to Vercel (`right2solve` project) with verified rollback drill (`P8.10`), wired to `right2solve.com` and `www.right2solve.com` via Squarespace DNS (`A` + `CNAME` records) and live HTTPS verification.

### Non-Goals
- No user accounts, login, comments, cookies, analytics trackers, or database.
- No active offensive security scanning, fuzzing, or request floods against `lefttosolve.com` (strictly passive, polite, rate-limited public GET/HEAD only; never calling `/api/desk/` or `/api/verdict`).
- No claiming peer review or retiring Clay/Mega-Atlas grand problems (`0 / 2,000` grand problems retired; explicitly marked `"Not peer reviewed"`).
- No `"0thernes LLC"` legal assertion.
- No gating CI, git hooks, branch protection, PR templates, Dependabot, or Copilot config (`R1`–`R4`).

### Anti-Goals
- Any self-contradictory count across pages, endpoints, Lean, or the PDF (eliminated via unified Dec 5 baseline + single-source generated datasets + automated cross-drift tests).
- Any double-counted or dual-classed Rule R7 finding (eliminated via 52 strictly unique, single-class findings).
- Any broken internal route (404), CSP console error, missing security header, or timeout-prone live API route.
- Any leaked, logged, or committed user credential.

---

## 3. Approaches Considered & Chosen Architecture

| Dimension | **Approach 1 (Selected): Unified Monorepo — Next.js App Router + TS + Tailwind v4 + Three.js + ECharts + Lean 4.35.0 + AMS-LaTeX** | Approach 2: Static Astro + Separate Paper Repo | Approach 3: Client-Only Vite SPA + External Worker |
|---|---|---|---|
| **Live LTS Delta Polling** | Hybrid Next.js Data Cache (`revalidate: 600`) + CDN `s-maxage=600, swr=3600` on lightweight probes + pinned heavy snapshot | Only 6h GitHub Actions static cron | Requires separate serverless proxy |
| **SEO / Academic Indexing** | Full SSR HTML + JSON-LD + `rel="canonical"` + dynamic OG + `/llms.txt` | Good SSR, weak dynamic filtering | Weak initial HTML for Scholar / crawlers |
| **Interactive Data Depth** | Instant filtering over 1,237 solvers, 32 benchmarks, live Lean-verified ORMEC sliders, 3D WebGL | Clunkier cross-island state | Good client state, slower first paint |
| **Security & SRE Control** | Native Vercel headers + strict CSP/HSTS/COOP/CORP + `/api/health` + `vercel rollback` | Static headers only | Split security policy across SPA & proxy |
| **Provenance Unity** | Single GitHub repo, single SWHID/DOI/SLSA bundle covering web + Lean + PDF | Split across 2 repos | No native formal/paper structure |

**Selected:** **Approach 1** (confirmed by owner).

---

## 4. Technical Architecture & Resolved Builder Calls

### 4.1 Unified Dec 5 Baseline & End-to-End Entity-Blind Scoring Rubric (Builder Call #1)
- **Single Authoritative Snapshot (`2026-12-05 UTC`):** All pages (`/`, `/scorecard`, `/explorer`, `/paper`, `/verify`), Lean 4.35.0 definitions, Python oracle, and TypeScript engine read from ONE unified Dec 5 post-publication state where all 7 frontier repos are live on GitHub (`51` active public Lean 4.35.0 repos, `48/51` zero-Mathlib, `227,377+` verified theorems/lemmas, `40` Tier-I papers, `33` Tier-I + `1` Tier-II = `34` live Zenodo DOIs, `57/57` SWHIDs, `120` active verified ledger results `R1..R120`, `110` ORCID public works, `66` frozen PDFs / `995` typeset pages, `6` independent kernels, `8` polyglot oracle languages, `9` strict external open-problem resolutions & Mazzotta `198` vs `202` erratum).
- **Historical Continuity Drawer:** The Dec 4 pre-publication state (`16,662` public-only theorems → `227,377+` Dec 5 surge; prior Dec 4 two-row `86.8` / `84.5` script output) is preserved transparently in a dated `"Dec 4 → Dec 5 Release Surge"` historical note—never mixed into live headline totals.
- **Entity-Blind Exact Integer/Rational Scoring Rubric (`Right2SolveScoring` — Identical Formula For Every Entity, Zero `if/else` Branching):**
  Each entity `e` is represented by a single raw record `EntityMetrics` of non-negative integers, evaluated uniformly into tenths (`0..1000`, representing `0.0..100.0`):
  - **`ASOI` (Academic Scholarly Output, max `1000`):**
    - `papers_pts = min(250, frozen_pdfs * 25)` (10 frozen papers saturates 25.0 pts)
    - `provenance_pts = min(100, dois * 10) + min(100, swhids * 10) + (if has_orcid then 50 else 0)` (25.0 pts max)
    - `research_pts = min(300, confirmed_research_named * 35)` (9 external resolutions saturates 30.0 pts; 4 = 14.0 pts; 3 = 10.5 pts)
    - `fidelity_pts = if reviewed_total == 0 then 0 else ((reviewed_total - flagged_bogus) * 200) / reviewed_total` (20.0 pts max; exact integer floor — `0thernes`: `120/120` = 200; `tatashbar`: `16/16` = 200; `Genbox`: `(633-327)/633` = 96; `AndrewG179`: `0/1` = 0!)
  - **`FVTAI` (Formal Verification & TCB Assurance, max `1000`):**
    - `kernel_pts = min(250, independent_kernels * 42)` (6 kernels → `250`; 1 kernel → `42`)
    - `tcb_pts = (zero_mathlib_pct * 150) / 100 + (choice_free_pct * 100) / 100` (25.0 pts max; `0thernes`: `94%` zero-Mathlib + `60%` choice-free = `201`; LTS: `0`!)
    - `scale_pts = min(200, (Nat.log2(proved_theorems + 1) * 200) / 18)` (20.0 pts max; pure `Nat.log2`, $2^{18} = 262{,}144$ saturates 20.0 pts; `0thernes` `227,377` → `log2 = 17` → `188`; `jleguina` `29,573` → `log2 = 14` → `155`; `marcusbuffett` `18,123` → `log2 = 14` → `155`)
    - `gate_pts = (if has_palomar_tamper then 100 else 0) + (if has_nonvacuity_adversarial then 100 else 0)` (20.0 pts max)
    - `hygiene_pts = (if zero_native_decide_and_custom_axioms then 50 else 0) + (if auto_implicit_false_enforced then 50 else 0)` (10.0 pts max; LTS gets `50` for banning `native_decide`, misses `50` for `autoImplicit = true` on proofs!)
  - **`RSEI` (Research Software Engineering & FAIR4RS/SLSA, max `1000`):**
    - `polyglot_pts = min(250, oracle_languages * 32)` (8 langs → `250`; 0 → `0`)
    - `crypto_pts = (if has_slsa then 100 else 0) + (if has_rfc3161 then 75 else 0) + (if has_ots then 75 else 0)` (25.0 pts max)
    - `ci_fair_pts = (fair4rs_checklist_passed * 250) / 16` (16-item verifiable FAIR4RS binary checklist; `0thernes` = `15/16` or `16/16`, LTS = `4/16` = `62`)
    - `falsify_pts = (if has_claims_ledger then 125 else 0) + (if has_prereg_or_limits then 125 else 0)` (25.0 pts max)
  - **`RCTI` (Raw External Catalog Speed & Crowd-Throughput, max `1000` — Identical Formula For All, Deliberately Favoring LTS!):**
    - `raw_vol_pts = min(400, (raw_catalog_proofs * 400) / 2027)` (normalized to LTS `#1 marcusbuffett = 2,027`; `0thernes` `120` ledger entries → `23` = `2.3` pts!)
    - `conf_sweep_pts = min(350, (confirmed_oeis_and_forum * 350) / 586)` (normalized to LTS `#1 jleguina = 586`; `0thernes` `0` OEIS/forum → `0`!)
    - `velocity_pts = min(250, (nine_day_prs * 250) / 2027)` (`0thernes` `120` → `14` = `1.4` pts → total `RCTI = 37` = **`3.7 / 100`**, completely honest, zero hand-assignment!)
  - **`ORMEC` (Weighted Composite, scaled by `100` in Lean = thousandths `0..100000`):**
    $$\mathrm{ORMEC}_{1000}(e; w_A, w_F, w_R, w_C) = w_A \cdot \mathrm{ASOI}(e) + w_F \cdot \mathrm{FVTAI}(e) + w_R \cdot \mathrm{RSEI}(e) + w_C \cdot \mathrm{RCTI}(e)$$
    Standard weights `(30, 30, 25, 15)` → `0thernes` scores **~`80.9 / 100`** vs. `jleguina` **~`22.7`**, `marcusbuffett` **~`24.8`**, `Genbox` **~`18.2`**, `tatashbar` **~`15.2`**, `coracle-us` **~`15.6`** — a **`> 3.2×` verified lead** AND strict dominance $\forall (w_A, w_F, w_R, w_C)$ with $w_A + w_F + w_R + w_C = 100 \land w_C \le 50$ proved in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0!
- **Zero-Estimate 32-Benchmark Matrix:** Qualitative `~` estimates from Dec 4 (FAIR4RS `~28/100`, Build Standard `~15/100`) are replaced with explicit auditable binary rubric counts (`FAIR4RS 16-Item Checklist: 15/16 vs 4/16`, `Anti-LTS 10-Class Mechanical Defenses: 10/10 vs 1/10`) verified by `scripts/verify_scoring_oracle.py`.

### 4.2 Deduplicated Dual 10-Class Rule R7 War Room — `52` Strictly Unique Findings (Builder Call #3)
To strictly obey Hard Rule `R7` (*one exact class per finding*) and Anti-Goal #1 (*zero double-counting or class contradictions*), the 8 overlapping web/infra items from the prior 40-item audit are relocated cleanly into Domain II with ONE canonical Rule R7 class and unified Dec 5 measurements:
- **Domain I — Mathematical, Formal-Verification & Governance (`32` strictly unique findings across all 10 Rule R7 classes):**
  - `bug` (3): Comment-lexer desync (`tools/lint.py:186` & `prooflen.py:14–26` missing `«...»`), stdout axiom-report forging (`tools/check.sh:140–141`), group-push fallback leaving `4,566` merged PRs uncredited (`tools/verdict_one.sh:604–606`).
  - `error` (1): Stale `2026-11-28` timestamps in `content/open_review.json` & `/status` despite active Dec 2–4 mutations.
  - `issue` (5): GitHub merge-ref collapse (`~4,200` PRs Dec 1), $O(N^2)$ open-PR mergeability storm (`tools/sweep_dead.py:4–5`), mass anti-spam suspensions (`verdict_one.sh:63`), review pipeline starvation (`8,258` pending; `663:1` 24h intake-to-confirm), GitHub token refusals (`verdict_one.sh:568, 597`).
  - `problem` (4): `71.2%` non-novel/defective reviewed rate (`94.5%` arXiv, `100%` Wikipedia), `41.5%` reduction-step leaf farming (`99` handles $\ge 90\%$ steps), `380,884` graveyard compute-waste loop (`Erdos597` 250×), `86.4%` unvetted MO/OEIS Q&A catalog pollution.
  - `concern` (3): Single-kernel monoculture (`Lean 4.33.1` + full Mathlib), unverified honor-system `/labs` AI attribution (`4,410` undeclared), zero scholarly publishing infrastructure (`0` papers, `0` DOIs, `0` ORCIDs, `0` letters).
  - `dilemma` (3): Merge-first throughput vs epistemic integrity (`verdict_one.sh:512`), single-veto community governance barred from confirming solves (`review_vote.py:373–375`), shortest-proof code-golf overwriting `proofs/<id>.lean` breaking citations (`prooflen.py:9`).
  - `conflict` (3): Leaderboard points directly rewarding unreviewed/bogus output (`87.2%` non-confirmed, `93,682` misstated pts), desk-lease protocol vs direct PR blasting (`AndrewG179` 41.6× bypass), prior-work attribution conflict (`arXiv:2610.17046` Issue `#194711` & `elsewhere_cleared.json` self-gaming).
  - `gap` (5): Zero formal-to-informal fidelity bridge (`STATEMENT_FIDELITY.md`/`NonVacuity`/`AdversarialTests`), zero multi-kernel & Palomar Comparator, zero compiled polyglot oracles, zero physics & OQP progress (`0/0/0/0` `/physics`; `0/28` OQP), zero permanent provenance (SWHID/SLSA/RFC 3161/OTS).
  - `hole` (4): Misstated-proof point retention (`93,682` pts never revoked), runtime `lakefile.toml` `autoImplicit = true` mutation on all `proof` files (`check.sh:53–61, 194`), incomplete 3-ID `FORMULA_BY_PERSON_ONLY` hardcode leaving other `data/placeholders.json` entries on `#oma_axioms skipping` (`lint.py:406–420`), self-formalization vacuity loophole (`lint.py:467–476`).
  - `blindspot` (1): Four-pillar epistemic blindspot (OEIS mirage `87.8%`, conflating kernel acceptance with mathematical truth, 2026 frontier domain blindness `>85%`, constructive/zero-Mathlib TCB blindness).
- **Domain II — White-Hat Cyber, SRE, DevSecOps & Full-Stack Web Engineering (`20` strictly unique findings, 2 per Rule R7 class, zero overlap with Domain I):**
  - `bug` (2): Live broken `/countries` `404` linked in top nav & `/live`; `/labs` proxy-prefix regex mis-attribution (`mistral-eu/deepseek-v4-1-flash-1017` credited to Mistral).
  - `error` (2): Stale 404 HTML shell `<title>` (`54,351` vs `/` `42,672` — `11,679`-problem discrepancy inside live templates); 8 mutually contradictory live counters across `/board`, `/calendar`, `/api/solved`, `/api/stats`, `/contributors`, `/live`, and `wiki.lefttosolve.com`.
  - `issue` (2): `8,861 ms` `/api/stats` TTFB (`3.42 MB`, `s-maxage=15`, no `stale-while-revalidate`) + `15.81 MB` unpaginated `/api/solved`; `4.41 MB` unsharded `/sitemap.xml` (`max-age=0`) + `186–313 KB` SSR HTML bloat (`1,926 ms` `no-store` on empty `/papers`).
  - `problem` (2): GitHub API HTTP `500` on per-path `/commits?path=` proof history; `502 Bad Gateway` / `503` outages on `status.`, `docs.`, `api.`, `desk.`, `blog.`, `physics.lefttosolve.com` & `shipfastwith.me`.
  - `concern` (2): Missing `Permissions-Policy`, `COOP`, `CORP`, and HSTS `preload` across both origins; unauthorized X crypto-token backer disclaimer risk in global footer.
  - `dilemma` (2): `cache-control: no-store` latency penalty on `/papers` vs edge staleness; aggressive Cloudflare UA/bot wall on `wiki.lefttosolve.com` blocking automated scholarly indexing vs scraper defense.
  - `conflict` (2): Split intra-org security posture (`wiki.lefttosolve.com` enforces 10-directive CSP + `DENY`, while flagship `lefttosolve.com` drops to `frame-ancestors 'self'` + `SAMEORIGIN`, and `/api/stats` strips CSP & `Referrer-Policy` completely); `robots.txt` advertises `4.41 MB` uncached sitemap while disallowing API desk paths.
  - `gap` (2): Missing RFC 9116 `/.well-known/security.txt` (`404`); zero Schema.org JSON-LD, zero `rel="canonical"` across all routes, zero `/llms.txt`, zero public `/api/health` or OpenAPI spec.
  - `hole` (2): Flagship `lefttosolve.com` CSP omits `default-src`, `script-src`, `object-src 'none'`, `base-uri`, and `form-action` while serving 13 `<script>` tags (`8` inline) — zero CSP XSS protection; unverified advisory desk handles allowing lease spoofing/squatting (`README.md:160`).
  - `blindspot` (2): Zero automated CI route-integrity or security-header regression tests (allowing live `/countries` 404 & stale shell titles in production); zero machine-verifiable API contracts or provenance headers for external researchers.

**Total = `52` strictly unique, zero-overlap, single-class Rule R7 findings (`32` Math/Formal + `20` Cyber/SRE/Web).**

### 4.3 Hybrid Lightweight Live + Pinned Heavy Snapshot Architecture (Builder Call #4)
Because `lefttosolve.com/api/stats` takes `8.86 s` (`3.42 MB`), `/sitemap.xml` is `4.41 MB`, `wiki.lefttosolve.com` applies a Cloudflare UA check, and serverless `fetch()` cannot inspect raw TLS cipher suites:
- **Request-Time Live Passive Probes (`GET /api/live-delta` & `GET /api/web-forensics`, Vercel Node runtime, Next.js Data Cache `revalidate = 600` for global deduplication + CDN `s-maxage=600, stale-while-revalidate=3600`):**
  - Hardcoded HTTPS-only allowlist (zero user-supplied URLs, zero SSRF, zero secrets required):
    1. `https://lefttosolve.com/` (GET first `64 KB` stream-truncated, `5,000 ms` timeout) → live `<title>` problem count, HTTP status, TTFB ms, live security headers (`CSP`, `HSTS`, `X-Frame-Options`, `Permissions-Policy`, `COOP`, `CORP`).
    2. `https://lefttosolve.com/countries` (GET first `32 KB`, `5,000 ms` timeout) → live HTTP status (`404` regression check!) + stale shell `<title>` divergence.
    3. `https://raw.githubusercontent.com/0thernes/0thernes-research-archive/main/registry/PAPERS.json` (`5,000 ms` timeout, `raw.githubusercontent.com` has no GitHub REST 60/hr IP rate limit!) → live `0thernes` Tier-I paper & DOI count.
  - Each live field carries `freshness: "live" | "pinned_baseline"`, measured `ttfb_ms`, and `checked_utc`. If any upstream probe stalls/errors, it degrades cleanly to the cryptographically pinned baseline without throwing 500s.
- **Pinned Heavy / Socket-Level Snapshot (`data/web_forensics_baseline.json`, generated by `scripts/capture_web_forensics.py` with SHA-256 hash):**
  - Supplies heavy/TLS-socket measurements (`TLSv1.3 TLS_AES_256_GCM_SHA384` via Python `ssl`, `/api/stats` `8,861 ms` & `3.42 MB`, `/api/solved` `15.81 MB`, `/sitemap.xml` `4.41 MB`, `wiki.lefttosolve.com` headers & 6.8 KB shell, `/.well-known/security.txt` 404) clearly tagged `freshness: "pinned_snapshot"` with capture UTC timestamp and reproducible CLI command!

### 4.4 Data Packaging, Clean-Clone `B01`/`B43` & Split API Budgets (Builder Call #5)
- **Raw → Derived Pipeline (`scripts/build_datasets.py`):**
  - Locally reads `0thernes-research-archive/registry/*.json` + prior chat raw evidence (`lts_api_solved.json`, `oma_open_review.json`, `oma_community_review.json`, `all_rankings_computed.json`) to produce compact, strictly projected JSON datasets committed under `data/` (with `data/MANIFEST.sha256` & `web/src/data/` symlinks/copies kept byte-identical by CI):
    - `data/scorecard.json` (`< 45 KB`): Unified Dec 5 summary, 32-benchmark matrix, 15 entity raw metrics + Lean-verified `ASOI/FVTAI/RSEI/RCTI/ORMEC` scores, LTS point/outcome breakdown, daily merge velocity, Dec 4→5 historical surge note.
    - `data/solvers.json` (`< 95 KB` raw / `< 30 KB` gzipped): Compact tuple/projected records for all `1,237` solvers (Top-25 + Research/Non-OEIS Top-10 named verbatim; `#26–#1,237` rank-indexed `solver_#NNNN`), served paginated via `GET /api/solvers?page=1&limit=50&sort=...&q=...` (`< 20 KB`/page) + compact scatter array (`< 35 KB` gzipped).
    - `data/audit.json` (`< 55 KB`): All `52` strictly unique Rule R7 findings (`32` Math/Formal + `20` Cyber/SRE/Web) with evidence URLs, file/line anchors, and `0thernes`/`right2solve.com` mechanical defenses.
    - `data/explorer.json` (`< 65 KB`): Projected `40` Tier-I papers + `17` Tier-II builds summary + `120` ledger summary (`A/B/C/D/E/F` distribution + key highlights) + `4` sovereign LTS Lean bridges + `9` strict external open resolutions.
    - `data/web_forensics_baseline.json` (`< 18 KB`): Passive HTTP/TLS/SEO/SRE telemetry snapshot.
  - **Clean-Clone Reproducibility (`B01` & `B43`):**
    - `python scripts/build_datasets.py --verify-only` runs in any clean clone and GitHub Actions CI with zero dependency on `Z:\` or `C:\Users\Alexa\...`, verifying every SHA-256 digest, JSON schema, cross-file count invariant, and Lean/Python/TS oracle parity!
    - The ~26 MB raw primary LTS evidence archive (`lts_api_solved.json`, `oma_open_review.json`, `oma_community_review.json`, SHA-256 recorded in `data/RAW_EVIDENCE_MANIFEST.sha256`) will be attached as a permanent GitHub Release asset on `v1.0.0` so any external researcher can reproduce raw-to-derived compilation end-to-end (`B43`).
- **Explicit Per-Endpoint Payload Budgets (`A37`, verified in Vitest/Playwright CI):**
  - `GET /api/health` `< 1 KB` (`< 50 ms` warm)
  - `GET /api/scorecard` `< 45 KB`
  - `GET /api/solvers` `< 25 KB` per page (`limit ≤ 100`) / `?view=scatter` `< 45 KB` gzipped
  - `GET /api/audit` `< 55 KB`
  - `GET /api/explorer` `< 65 KB`
  - `GET /api/live-delta` `< 15 KB`
  - `GET /api/web-forensics` `< 25 KB`

### 4.5 Monorepo Layout, Security Headers & Runtime Choices (Builder Call #6)
- **Runtime:** Pure ESM strict TypeScript (`strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`) on Next.js 16 + React 19 + Tailwind CSS v4 + custom `cyber-tokens.css` (replacing Bootstrap to avoid CSS fights with dark-crimson HUD & WebGL) + Three.js (`@react-three/fiber`, `@react-three/drei`, lazy-loaded with WebGL/reduced-motion fallback) + Apache ECharts + self-hosted `next/font/google` (`Space Grotesk`, `Inter`, `JetBrains Mono`) + self-hosted `KaTeX`. Built/tested with local `Node v25.8.2` + `npm` (Vercel default) and 100% Bun-compatible scripts.
- **Security Headers (`web/next.config.ts`):**
  - `Strict-Transport-Security: max-age=63072000; includeSubDomains; preload`
  - Strict `Content-Security-Policy` (no `unsafe-eval`, `object-src 'none'`, `base-uri 'self'`, `frame-ancestors 'none'`, `form-action 'none'`, `img-src 'self' data: blob:`, `font-src 'self'`, `connect-src 'self'`, `upgrade-insecure-requests`; verified with zero CSP console errors in Playwright!)
  - `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `Referrer-Policy: strict-origin-when-cross-origin`, `Permissions-Policy` denying camera/mic/geo/usb/payment/sensors, `Cross-Origin-Opener-Policy: same-origin`, `Cross-Origin-Resource-Policy: same-origin`, `X-DNS-Prefetch-Control: off`.
- **Routes:** `/` (Executive Command Deck + 3D Crimson Verification Lattice + KPI Strip + Live Delta + Interactive Previews), `/scorecard` (32 Benchmarks + Lean-Verified ORMEC Simulator + Top-25 X-Ray + 1,237-Solver Scatter), `/audit` (52-Finding Dual 10-Class Rule R7 War Room), `/explorer` (40 Tier-I Papers + 120 Ledger Results + 4 Sovereign LTS Bridges), `/forensics` (Live Passive Cyber/SRE/DevSecOps Header, Latency, Payload & SEO Diff), `/paper` (Interactive White Paper Reader + PDF Download + BibTeX/CFF), `/verify` (Lean 4.35.0 `#print axioms`, 6-Kernel Receipts, SHA-256, Tamper Tests, Replication Protocol).
- **Deployment & Auth Cutover:** Local build, Lean 4.35.0 proofs, Python oracle, Tectonic AMS-LaTeX PDF, Playwright E2E/header/link tests, and `Audit-Repo.ps1` execute end-to-end automatically. For `github.com/0thernes/right2solve` push, Vercel deployment + rollback drill, and Squarespace DNS cutover (`right2solve.com` + `www.right2solve.com`), the owner completes interactive CLI/browser login cleanly with zero raw password storage.

---

## 5. What Is Left to the Builder (Next Phase: `superpowers:writing-plans`)
- Exact React/Three.js/ECharts component internals, GLSL shader uniforms, Playwright assertion selectors, Lean proof tactics inside `Right2SolveScoring/*.lean`, LaTeX prose/figures in `paper/main.tex`, and step-by-step trunk-based commit sequence straight to `main`.
