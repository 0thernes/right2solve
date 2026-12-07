# Replication Protocol (`REPLICATION.md`)

External researchers can independently verify every dataset, Lean 4.35.0 formal proof, TypeScript/Next.js API contract, Playwright E2E check, AMS-LaTeX white paper, and SHA-256 / RFC 3161 cryptographic receipt in this repository from a clean clone without access to local author drives or credentials.

## 1. Prerequisites

- **Python:** `3.12+` (`3.13` recommended; stdlib only for `build_datasets.py`, `verify_scoring_oracle.py`, and `check_readme_axioms.py`; `pytest`, `pyyaml`, `jsonschema` for test & schema suites)
- **Lean 4:** `elan` with pinned `leanprover/lean4:v4.35.0` (automatically read from `lean/lean-toolchain`; zero Mathlib download required)
- **Node.js:** `24.x` (`npm 11.x`; Playwright Chromium installed via `npx playwright install --with-deps chromium`)
- **LaTeX:** `tectonic 0.17.0` (standalone XeTeX/AMS-LaTeX compiler)
- **Cryptographic Verification:** `sha256sum` / `openssl` (`3.x`, for RFC 3161 `.tsr` verification)

## 2. Full Clean-Clone Verification Pipeline

Run these commands from the repository root on Linux/macOS (or use PowerShell equivalents on Windows):

### Step 1 — Deterministic Datasets, Exact Python Oracle & Schema Contracts
```bash
python3 scripts/build_datasets.py --verify-only
python3 scripts/verify_scoring_oracle.py
pytest tests/test_datasets_and_oracle.py -v
python3 -c "import json, yaml, jsonschema; jsonschema.Draft202012Validator(json.load(open('repo-standard.schema.json', encoding='utf-8'))).validate(yaml.safe_load(open('repo.yaml', encoding='utf-8'))); yaml.safe_load(open('api/openapi.yaml', encoding='utf-8')); yaml.safe_load(open('CITATION.cff', encoding='utf-8')); yaml.safe_load(open('lean/formalization.yaml', encoding='utf-8')); json.load(open('.zenodo.json', encoding='utf-8')); print('ALL SCHEMAS & CONTRACTS VALID')"
```

### Step 2 — Zero-Mathlib Lean 4.35.0 Six-Kernel Verification & Tamper Rejection
```bash
# Cross-platform core build, fresh kernel replay & README verbatim axiom parity:
(cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean)
python3 scripts/check_readme_axioms.py

# Full 6-kernel Linux replay + bubblewrap Palomar comparator + live negative tamper gates:
bash scripts/verify_lean_six_kernels.sh
```

### Step 3 — Next.js 16 Typecheck, Lint, Vitest, Production Build & Playwright E2E
```bash
cd web
npm ci
npm run typecheck
npm run lint
npm test
LTS_PROBE_DISABLED=1 npm run build
npx playwright install --with-deps chromium
npx playwright test
cd ..
```

### Step 4 — Tectonic AMS-LaTeX White Paper & Clean-Room arXiv Bundle
```bash
mkdir -p paper/build
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs

# Verify byte-identical PDF parity (dist/ vs web/public/paper/):
cmp -s dist/Donahue_2026_right2solve_forensic_audit.pdf web/public/paper/Donahue_2026_right2solve_forensic_audit.pdf

# Clean-room compile dist/arxiv_submission.tar.gz in /tmp:
rm -rf /tmp/r2s_arxiv && mkdir -p /tmp/r2s_arxiv
tar -xzf dist/arxiv_submission.tar.gz -C /tmp/r2s_arxiv
(cd /tmp/r2s_arxiv && tectonic -X compile main.tex --keep-logs)
```

### Step 5 — Cryptographic Manifests, RFC 3161 Timestamp & Build Standard Audit
```bash
cmp -s CHECKSUMS.sha256 MANIFEST.sha256
sha256sum -c CHECKSUMS.sha256
(cd data && sha256sum -c MANIFEST.sha256)
# Cryptographically verify DigiCert TSA signature chain (on Windows Git Bash use:
#   -CAfile "C:/Program Files/Git/usr/ssl/certs/ca-bundle.crt"):
openssl ts -verify -data MANIFEST.sha256 -in MANIFEST.sha256.tsr -CAfile /etc/ssl/certs/ca-certificates.crt
openssl ts -reply -in MANIFEST.sha256.tsr -text

# Report-only Build Standard v1.2.0 score:
bash scripts/audit-repo.sh .          # Linux / macOS
pwsh -File scripts/Audit-Repo.ps1     # Windows PowerShell 7
```

Raw `> 5 MB` primary LTS JSON evidence used to compile the derived datasets in `data/` is SHA-256-indexed in `data/RAW_EVIDENCE_MANIFEST.sha256` and attached as a verified archive asset on public GitHub Release `v1.0.0`.

## Replication Log

| Date | Replicator | Environment | Version | Result | Notes |
|---|---|---|---|---|---|
| 2026-12-07 | Alexander Stephen Donahue (author cold-start run) | Windows 11 x86-64, Lean 4.35.0, Rust 1.94, Zig 0.17.1, GCC 15.2, NASM 2.16, Eshkol, Tectonic | 1.1.0 | PASS | Verified Pillar I (`build_datasets --verify-only`, `verify_scoring_oracle`, 48 ORMEC theorems, `check_readme_axioms`) + Pillar II (60 causality/errata theorems across 6 Lean kernels, 9 polyglot/companion engines, 6/6 ASM/C mutants killed, 9-page PDF `0.00 pt` overfull) + DigiCert RFC 3161 TSA |

*External third-party independent replication entries will be appended to this table upon community verification.*
