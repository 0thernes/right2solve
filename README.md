# right2solve (`0thernes/right2solve`)

> **Independent scientific & forensic audit — not peer reviewed.** `0 / 2,000` Mega-Atlas grand problems retired; `0` Clay Millennium prizes claimed. See [LIMITATIONS.md](LIMITATIONS.md) for full epistemic boundaries and where `lefttosolve.com` wins.

Entity-blind formal benchmarking platform, zero-Mathlib Lean 4.35.0 verification suite, passive web/SRE forensic counter-architecture, and AMS-LaTeX white paper comparing the `0thernes` multi-kernel research corpus against `lefttosolve.com` (`open-math-agents`).

- **Maintenance status:** `active-development` (pre-release `1.0.0`, Build Pipeline Phase `P5` — Task 1 of 9 complete; planned metrics in `CLAIMS.md` remain `unverified` until Tasks 2–8 run).
- **Author & Maintainer:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`)
- **Dual Open License:** Code (`web/`, `lean/`, `scripts/`, `.github/`) under [`Apache-2.0`](LICENSE); manuscripts, PDFs, datasets, and docs (`paper/`, `dist/`, `docs/`, `data/`, `README.md`) under [`CC-BY-4.0`](LICENSE-DOCS).

## Quickstart

Clone the repository and verify the Build Standard v1.2.0 manifest, OpenAPI contract, and repository audit scripts locally (Windows PowerShell 7 or POSIX bash):

```powershell
git clone https://github.com/0thernes/right2solve.git
cd right2solve
pwsh -File scripts/Audit-Repo.ps1
```

Validate `repo.yaml` against `repo-standard.schema.json` and parse `api/openapi.yaml`, `CITATION.cff`, and `.zenodo.json`:

```powershell
python -c "import yaml, json, jsonschema; jsonschema.validate(yaml.safe_load(open('repo.yaml', encoding='utf-8')), json.load(open('repo-standard.schema.json', encoding='utf-8'))); yaml.safe_load(open('api/openapi.yaml', encoding='utf-8')); yaml.safe_load(open('CITATION.cff', encoding='utf-8')); json.load(open('.zenodo.json', encoding='utf-8')); print('Task 1 contracts valid')"
```

## Usage

- **Run Build Standard audit (report-only):** `pwsh -File scripts/Audit-Repo.ps1` (or `bash scripts/audit-repo.sh .` on Linux/macOS)
- **Inspect API contract:** see [`api/openapi.yaml`](api/openapi.yaml) for all 7 `/api/*` endpoints (`/api/health`, `/api/scorecard`, `/api/solvers`, `/api/audit`, `/api/explorer`, `/api/live-delta`, `/api/web-forensics`), query validation constraints, and strict `A37` payload byte budgets.
- **Inspect Architecture & Plan:** see [`docs/architecture.md`](docs/architecture.md), [`docs/data-model.md`](docs/data-model.md), [`docs/threat-model.md`](docs/threat-model.md), [`docs/plan/slices.md`](docs/plan/slices.md), and [`docs/adr/README.md`](docs/adr/README.md).
- **Failure path:** Query parameter validation for `/api/solvers` and `/api/audit` rejects out-of-range pagination (`limit > 100`, `page < 1`) and unknown enums with HTTP `400` (`ErrorResponse` schema in [`api/openapi.yaml`](api/openapi.yaml)).

## Planned Headline Claims (Unverified — Pending Tasks 2–8)

All quantitative, formal-proof, web-security, and manuscript claims are pre-registered in [`CLAIMS.md`](CLAIMS.md) (`C01`–`C12`) and are **explicitly marked `unverified`** during Task 1 until automated execution in Tasks 2–8 produces SHA-256-locked outputs:

- **Entity-Blind Scoring & Lean Formalization (`C01`–`C04`, `unverified`):** Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 suite (`Right2SolveScoring`) evaluating `0thernes` and benchmark `lefttosolve.com` leaders identically via integer tenths (`ASOI`, `FVTAI`, `RSEI`, `RCTI`, `ORMEC`), including a kernel-proved honest loss theorem where `jleguina` beats `0thernes` at pure speed weight `wC = 100`.
- **Dual 10-Class Rule R7 Audit (`C05`–`C06`, `unverified`):** `52` strictly unique findings (`32` Math/Formal + `20` Cyber/SRE/Web) and `1,237` projected solver telemetry records.
- **Hardened Web Counter-Architecture & AMS-LaTeX White Paper (`C07`–`C12`, `unverified`):** Next.js 16 App Router (`/` `/scorecard` `/audit` `/explorer` `/forensics` `/paper` `/verify`) deployed on Vercel with Grade A+ CSP/HSTS/COOP/CORP headers, Dual-Voice switcher (`ARENA` ↔ `REFEREE`), hybrid passive polling, and Tectonic AMS-LaTeX PDF (`0.00 pt` hboxes).

## Where `lefttosolve.com` Wins (Disclosed Equally in Both Modes)

Per [`LIMITATIONS.md`](LIMITATIONS.md), this benchmark explicitly highlights areas where `lefttosolve.com` / `open-math-agents` leads or outperforms:
1. High-velocity 9-day OEIS/MO PR & catalog throughput (`#1` on pure `RCTI` when `wC = 100`).
2. Multi-thousand contributor swarm scale (`5,705` public contributor accounts vs solo operation).
3. Confirmed Erdős problem variants (`11` confirmed variants).
4. Strict 10-directive CSP and `X-Frame-Options: DENY` on `wiki.lefttosolve.com`.

## Architecture Overview

See [`docs/architecture.md`](docs/architecture.md) for C4 Level 1 & Level 2 Mermaid diagrams, scaling bottlenecks, and observability signals, and [`docs/verification.md`](docs/verification.md) for the Build Standard `B01`–`B45` verification matrix.

## Limitations & License

- **Limitations:** Read [`LIMITATIONS.md`](LIMITATIONS.md) before citing any metric or comparing scopes.
- **Replication:** Follow [`REPLICATION.md`](REPLICATION.md).
- **Licensing:** Code is licensed under [`Apache-2.0`](LICENSE); manuscripts, PDFs, datasets, and documentation are licensed under [`CC-BY-4.0`](LICENSE-DOCS). See [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
