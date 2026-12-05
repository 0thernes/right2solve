# Data Model (`docs/data-model.md`)

All runtime datasets are read-only, SHA-256-verified JSON artifacts compiled by `scripts/build_datasets.py` from `0thernes-research-archive/registry/*.json`, raw archived LTS evidence (`DATA_RELEASE_MANIFEST`), and passive HTTP/TLS snapshots. Zero relational database and zero user PII exist.

## Canonical Entities (`P3.02`)

### 1. `EntityMetrics` (Shared verbatim across Lean 4.35.0, Python, and TypeScript)
- **Primary Key:** `id` (`string`, e.g. `"othernes"`, `"jleguina"`, `"marcusbuffett"`, `"Genbox"`, `"tatashbar"`, `"coracle-us"`, `"AndrewG179"`)
- **Source of Truth:** `data/scorecard.json` (compiled from `0thernes-research-archive` + pinned LTS ledger/API snapshots) and mirrored as literal constants in `lean/Right2SolveScoring/Definitions.lean`.
- **Fields (28 canonical fields):**
  - Identity: `id: string`, `name: string`, `role: string`
  - Scholarly (`ASOI` inputs): `frozen_pdfs: nat`, `dois: nat`, `swhids: nat`, `has_orcid: bool`, `confirmed_research: nat`, `reviewed_total: nat`, `flagged_bogus: nat`
  - Formal/TCB (`FVTAI` inputs): `independent_kernels: nat`, `zero_mathlib_pct: nat (0..100)`, `choice_free_pct: nat (0..100)`, `proved_theorems: nat`, `has_palomar_tamper: bool`, `has_nonvacuity_adversarial: bool`, `zero_native_custom_ax: bool`, `auto_implicit_false: bool`
  - Engineering/FAIR (`RSEI` inputs): `oracle_languages: nat`, `has_slsa: bool`, `has_rfc3161: bool`, `has_ots: bool`, `fair4rs_passed: nat (0..16)`, `has_claims_ledger: bool`, `has_prereg_limits: bool`
  - Throughput (`RCTI` inputs): `raw_catalog_proofs: nat`, `confirmed_oeis_forum: nat`, `nine_day_prs: nat`

### 2. `ScoreBreakdown`
- **Primary Key:** `entity_id` (foreign key -> `EntityMetrics.id`)
- **Source of Truth:** Computed deterministically by `Right2SolveScoring` (Lean), `scripts/verify_scoring_oracle.py` (Python `fractions.Fraction`), and `web/src/lib/scoring.ts` (TypeScript integer math).
- **Fields:** `asoi: 0..1000`, `fvtai: 0..1000`, `rsei: 0..1000`, `rcti: 0..1000`, `ormec_default_1000: 0..100000` (scaled thousandths at `(30, 30, 25, 15)`).

### 3. `AuditFinding`
- **Primary Key:** `id` (`"MF-01".."MF-32"`, `"CW-01".."CW-20"`)
- **Source of Truth:** `data/audit.json` (`52` strictly unique entries).
- **Fields:** `id`, `domain` (`"math_formal" | "cyber_web"`), `r7_class` (exactly one of the 10 Rule R7 enums), `severity` (`"critical" | "high" | "medium"`), `title`, `evidence_summary`, `source_anchor` (GitHub file/line or public HTTP/header path), `r2s_defense` (mechanical prevention in `right2solve.com` / `0thernes`).

### 4. `SolverRecord`
- **Primary Key:** `rank` (`1..1237`)
- **Source of Truth:** `data/solvers.json` (projected from pinned `lts_api_solved.json` + `oma_open_review.json`).
- **Privacy & Attribution Rule:** Public Top-25 official leaders + Research/Non-OEIS Top-10 retain verbatim handles; ranks `#26..#1237` outside Research Top-10 are mapped to `solver_#NNNN`.
- **Fields:** `rank`, `handle`, `is_named`, `official_points`, `total_prs`, `confirmed_open`, `confirmed_research`, `flagged_bogus`, `flagged_rate_bps` (basis points `0..10000`), `pending_prs`.

### 5. `PaperRecord`
- **Primary Key:** `id` (`"0TH-2026-001".."0TH-2026-040"`)
- **Source of Truth:** `data/explorer.json` (projected from `0thernes-research-archive/registry/PAPERS.json`, `RESULTS_LEDGER.json`, and `SOLVED_AND_ATLAS_BRIDGE.json`).
- **Fields:** `id`, `slug`, `title`, `version`, `commit_sha`, `lean_theorems`, `zero_mathlib: bool`, `kernels: int`, `zenodo_doi` (nullable), `swhid` (nullable), `tier`.

### 6. `WebForensicsSnapshot`
- **Primary Key:** `target_origin` (`"https://lefttosolve.com"`, `"https://wiki.lefttosolve.com"`, `"https://right2solve.com"`)
- **Source of Truth:** `data/web_forensics_baseline.json` (created by `scripts/capture_web_forensics.py`) merged with `revalidate: 600` live passive probes in `/api/web-forensics` and `/api/live-delta`.
- **Fields:** `target_origin`, `checked_utc`, `freshness` (`"live" | "pinned_baseline" | "pinned_snapshot"`), `http_status`, `ttfb_ms`, `tls_cipher`, `payload_bytes`, `headers` (CSP, HSTS, XFO, Permissions-Policy, COOP, CORP, Referrer-Policy), `seo_flags` (`canonical`, `json_ld`, `security_txt`, `llms_txt`), `countries_status`.

## Retention & Ownership (`P3.02`, `A35`)

- **Ownership:** Single-author repository (`0thernes/right2solve`); derived JSON files in `data/` are immutable per commit and locked by `data/MANIFEST.sha256`.
- **Retention:** No user-generated records or personal logs exist (`0`-day PII retention). Raw >5 MB upstream snapshots are retained as SHA-256-verified release assets (`data/RAW_EVIDENCE_MANIFEST.sha256`), never in Git history (`A24`).
