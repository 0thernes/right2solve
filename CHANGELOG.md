# Changelog

All notable changes to `0thernes/right2solve` are documented here following Keep a Changelog format.

## [Unreleased]

- Queued Tasks 2–9: deterministic forensic data pipeline & Python oracle, zero-Mathlib Lean 4.35.0 formal proofs, Next.js 16 web platform & 7 APIs, Three.js + ECharts cyber-crimson UI, Tectonic AMS-LaTeX white paper, informational CI + provenance stamps, and live deployment to `right2solve.com`.

## [1.0.0] - 2026-12-05 (Task 1 Pre-Release Foundation)

### Added
- Initialized Git repository on `main` (`0thernes/right2solve`), `VERSION` (`1.0.0`), dual open licensing (`LICENSE` Apache-2.0, `LICENSE-DOCS` CC-BY-4.0), `THIRD_PARTY_NOTICES.md`, `CITATION.cff`, and `.zenodo.json`.
- Added Build Standard v1.2.0 governance and agent entry points (`AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`, `SECURITY.md`, `CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `SUPPORT.md`, `LIMITATIONS.md`, `REPLICATION.md`, `ROADMAP.md`, `CLAIMS.md` with `C01`–`C12` marked `unverified`, `repo-standard.schema.json`, `repo.yaml`, `justfile`, `.gitignore`, `.gitattributes`, `.editorconfig`, `.gitleaks.toml`, `.env.example`).
- Copied Build Standard audit scripts (`scripts/Audit-Repo.ps1`, `scripts/audit-repo.sh`, `scripts/audit-checks.tsv`) and patched `Test-TextFile` in `scripts/Audit-Repo.ps1` to resolve relative paths via `Join-Path $Root $f` on bracketed workspace paths.
- Authored Build Pipeline Models v1.1.1 planning, architecture, data-model, STRIDE/OWASP threat-model, cost-model, failure-modes, stack-matrix, deploy, runbook, verification docs, ADRs `0001`–`0004`, and `api/openapi.yaml` (`OpenAPI 3.1.0`) covering all 7 `/api/*` endpoints.
