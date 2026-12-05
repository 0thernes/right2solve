# Replication Protocol (`REPLICATION.md`)

External researchers can independently verify this repository from a clean clone without access to local author drives or credentials.

## Current Stage (Task 1 — Repository & Standards Foundation)

Run these commands now on a clean clone of this commit:

```powershell
# 1. Validate repo.yaml strictly against repo-standard.schema.json + YAML/JSON contracts
python -c "import yaml, json, jsonschema; s=json.load(open('repo-standard.schema.json', encoding='utf-8')); d=yaml.safe_load(open('repo.yaml', encoding='utf-8')); jsonschema.validate(d, s); yaml.safe_load(open('api/openapi.yaml', encoding='utf-8')); yaml.safe_load(open('CITATION.cff', encoding='utf-8')); json.load(open('.zenodo.json', encoding='utf-8')); print('ALL SCHEMAS & CONTRACTS VALID')"

# 2. Run the Build Standard v1.2.0 repository audit (Windows PowerShell)
pwsh -File scripts/Audit-Repo.ps1
```

On POSIX shells (`Linux` / `macOS`), run:

```bash
bash scripts/audit-repo.sh .
```

## Full End-to-End Pipeline (Implemented Across Tasks 2–8)

Once Tasks 2–8 land, full clean-clone replication runs via:

1. **Deterministic Data & Python Exact Oracle (Task 2):**
   `python scripts/build_datasets.py --verify-only && python scripts/verify_scoring_oracle.py && pytest tests/test_datasets_and_oracle.py -v`
2. **Zero-Mathlib Lean 4.35.0 Six-Kernel Verification & Tamper Test (Task 3):**
   `cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean`
3. **Web Typecheck, Unit/Property/Failure-Injection Tests, Build & Playwright E2E (Tasks 4–6):**
   `cd web && npm ci && npx tsc --noEmit && npm test && npm run build && npx playwright test`
4. **Tectonic AMS-LaTeX PDF & Clean-Room arXiv Bundle (Task 7):**
   `tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates`

Raw >5 MB primary LTS JSON evidence used to compile the derived datasets in `data/` will be attached as a SHA-256-verified asset to GitHub Release `v1.0.0` (Task 9).

## Replication Log

| Date | Replicator | Environment | Version | Result | Notes |
|---|---|---|---|---|---|
| 2026-12-05 | Alexander S. Donahue (author, automated verification) | Windows 11, PowerShell 7.6.10, Python 3.12 (`pyyaml`, `jsonschema`), Git 2.56.1 | `1.0.0` (Task 1) | PASS (Task 1 checks) | Schema validation (`repo.yaml` vs `repo-standard.schema.json`), OpenAPI/CFF/Zenodo parse, zero unformed LLC strings, and `Audit-Repo.ps1` baseline recorded prior to Tasks 2–9. |
