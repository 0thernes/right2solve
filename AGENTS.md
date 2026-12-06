# AGENTS.md

Canonical instructions for every coding agent working in `0thernes/right2solve` (`https://right2solve.com`).
`CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, and `llms.txt` only point here. Edit this file, never the pointers.

## Project & Pipeline State

- **Name:** `right2solve` (`https://github.com/0thernes/right2solve`, canonical site `https://right2solve.com`)
- **Purpose:** Solo-operated scientific benchmarking platform, zero-Mathlib Lean 4.35.0 formal verification suite, passive web/SRE forensic counter-architecture, and Tectonic AMS-LaTeX white paper auditing `lefttosolve.com` (`open-math-agents`).
- **Owner & Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID `0009-0006-8168-9648` · `0_0@0thernes.art` · `https://github.com/0thernes`)
- **Current Build Pipeline Phase:** `P7` (Verify — local verification, informational CI, closed `CLAIMS.md`, and SHA-256 + RFC 3161 cryptographic provenance complete; Tasks 1–8 complete, release/deploy pending)
- **Target Profile & Deploy Target:** `T02` (Full-stack web app, adapted with zero DB/accounts) · `D02` (Vercel)
- **Process Models:** `M04` (Iterative), `M12` (DevOps CALMS), `M14` (Trunk-based development), `M17` (SRE), `M21` (DevSecOps)
- **Governing Standards:**
  - Build Standard for LLMs `v1.2.0` (`I:\All GH Repos\Repo Checklist\build-standard\build-standard.md`, checklist in `repo.yaml` & `docs/verification.md`)
  - Build Pipeline Models `v1.1.1` (`I:\All GH Repos\Build Pipeline Models\build-pipeline-models\build-pipeline-models.md`, checklist in `docs/plan/checklist.md`)
  - Defensible Independent AI Research Playbook `v1.3` (`I:\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md`)
- **Manifest:** `repo.yaml` validated against `repo-standard.schema.json` (Draft 2020-12)
- **Status:** `pre-release` (Tasks 1–8 complete and verified locally; public GitHub release, Vercel deployment, DNS cutover & archive registration pending)
- **Dev Container Rationale (P5.07):** Not added because the repository separates stateless Node/Next.js (`web/`), pure Python (`scripts/`), pinned `elan` Lean 4.35.0 (`lean/lean-toolchain`), and standalone Tectonic (`paper/`), all reproducible cleanly on Windows/Linux/macOS in GitHub Actions without Docker-in-Docker overhead.

## Identity, Licensing & Epistemic Constraints (Mandatory)

1. **Identity:** Author/copyright holder is strictly `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`). `0thernes` is the research lab / GitHub handle only. **NEVER assert an unformed LLC corporate entity anywhere.**
2. **Dual License:** `Apache-2.0` (`LICENSE`) for code (`web/`, `lean/`, `scripts/`, `.github/`); `CC-BY-4.0` (`LICENSE-DOCS`) for manuscripts, PDFs, datasets, and docs (`paper/`, `dist/`, `docs/`, `data/`, `README.md`).
3. **Epistemic Honesty:** Explicitly state `"Independent scientific & forensic audit — not peer reviewed"`, report `0 / 2,000` Mega-Atlas grand problems retired, and report where `lefttosolve.com` wins equally in both Arena and Referee modes. Never present unverified claims as verified (`R6`, `P2.07`, `AI06`).
4. **Passive-Only Forensic Ethics & Secrets Hygiene:** Public HTTP GET/HEAD only (never call `/api/desk/` or `/api/verdict`, zero weaponized exploit PoCs, zero fuzzing of third-party hosts). Zero user accounts, zero DB, zero cookies, zero third-party analytics. Never commit, log, or echo any token or password.
5. **Dual-Target Lean Rule:** `lean/` must stay zero-Mathlib and `0` `Classical.choice` (`[propext, Quot.sound]`, `autoImplicit = false`, `module` headers).

## Commands

Every command below is non-gating. Local toolchains verified on this host: `Git 2.56.1`, `PowerShell 7.6.10`, `Node v25.8.2` (`npm 11.11.1`), `Python 3.13` / `Python 3.12` (`pyyaml`, `jsonschema`), `Lean 4.35.0`, `Tectonic 0.17.0`, `OpenSSL 3.5.9`.

- `pwsh -File scripts/Audit-Repo.ps1` (or `bash scripts/audit-repo.sh .`): report-only Build Standard v1.2.0 score
- `python3 scripts/build_datasets.py --verify-only && python3 scripts/verify_scoring_oracle.py && python3 scripts/check_readme_axioms.py`
- `cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean`
- `cd web && npm run typecheck && npm run lint && npm test && LTS_PROBE_DISABLED=1 npm run build && npx playwright test`
- `just setup` / `just data` / `just lean` / `just test` / `just lint` / `just build` / `just paper` / `just checksums` / `just reproduce` / `just deploy` / `just rollback` (see `justfile`)

## Hard Rules (`R1`–`R9`)

- **R1.** Nothing may gate, block, or slow a commit or push (no branch protection, no required status checks, no commit/tag signing, no git hooks, no merge queues).
- **R2.** Commit and push straight to `main`. Zero PRs and zero feature branches.
- **R3.** CI is strictly informational; red runs are findings fixed forward on `main`.
- **R4.** Banned files/tools: no Dependabot/Renovate, no PR templates, no CodeRabbit, no `.github/copilot-instructions.md`, no `FUNDING`.
- **R5.** One-person lean, not corporate.
- **R6.** Never fabricate numbers, outputs, badges, or verification claims; unverified stays `unverified`.
- **R7.** Classify every finding as **exactly one** of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- **R8.** Precedence: Owner's explicit instruction > Hard Rules `R1`–`R9` > Standard items > Ecosystem conventions.
- **R9.** Deploy safety comes from preview deploys, deterministic fallbacks/kill switches, `/api/health`, and tested one-command `vercel rollback` — never gates.

## Finding Classes (Rule R7)

- `bug`: Defect in program logic (code runs differently from specification).
- `error`: Wrong artifact or failed execution outside program logic (wrong count, config, doc, build).
- `issue`: Weakness in something working (unclear, fragile, hard to maintain).
- `problem`: External obstacle outside the repo (upstream 500, expired token, network block).
- `concern`: Latent risk (security, cost, legal, maintenance exposure).
- `dilemma`: Valid trade-off requiring owner decision.
- `conflict`: Contradiction between two requirements, sources, or rules.
- `gap`: Missing required/expected artifact or feature.
- `hole`: Missing test, check, or safeguard letting defects pass unnoticed.
- `blindspot`: Unexamined assumption, platform, or edge case.

## Known Traps

- **PowerShell Bracketed Workspace Path:** This workspace path contains literal `[Vibe Coded (AI)]`. PowerShell treats `[...]` as wildcard patterns unless `-LiteralPath` is passed (`Test-Path` without `-LiteralPath` silently returns `$false`!). Always pass `-LiteralPath` to PowerShell file cmdlets, never pass bracketed paths to `Start-Process -WorkingDirectory`, and ensure `.NET` file calls resolve via `Join-Path $Root $f` (already patched in `scripts/Audit-Repo.ps1`).
- **`dist/` in `.gitignore`:** Do NOT ignore `dist/` globally because `dist/Donahue_2026_right2solve_forensic_audit.pdf` and `dist/arxiv_submission.tar.gz` are tracked frozen release artifacts (Task 7).
- **`repo.yaml` Regex & Schema Sensitivity:** Keep every `items:` entry on a single line (`  A01: {status: ...}`) with 2-space indent so both `repo-standard.schema.json` (`additionalProperties: false`) and `scripts/Audit-Repo.ps1` parse cleanly.
- **`.superpowers/` Ignored:** `.superpowers/` holds local SDD planning artifacts and MUST remain git-ignored (never staged/committed); `docs/superpowers/` holds durable spec/plan documentation and stays committed.
