# AGENTS.md — Canonical Agent Instructions (`lts-epistemic-collapse-frontier`)

## Purpose
`lts-epistemic-collapse-frontier` (v1.0.0) delivers a 100% zero-overlap, commit-pinned three-site forensic errata audit of Left to Solve (`lefttosolve.com`, `wiki.lefttosolve.com`, `github.com/lefttosolve2/open-math-agents` commit `703e2bea58a9db0719815619f7453cbea350677a`, `2026-12-07T08:22:34Z`), paired with:
1. A five-link zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization (`lean/LtsEpistemic/`) verified independently across all **6 local Lean 4.35.0 kernels** (`lake build --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus 3 live negative tamper gates.
2. Nine classical polyglot & quantum-simulator differential stacks (Safe Rust `#![forbid(unsafe_code)]`, Zig, ISO C11 + UBSan + 6/6 mutation kills, ISO C++20 `constexpr`, hand-written x86-64 Microsoft x64 ABI Assembly, Eshkol R7RS Scheme, Moonlab WASM, QGTL C11, QRNG C11 deterministic classical mixer) sharing unanimous FNV-1a64 digest `898c7cd80bcb3456` — explicitly separated outside the Lean kernel trust base.
3. Constructive, polite outreach dossiers (`outreach/github_review_reports/`, `outreach/patches/`, `outreach/author_letters/`), a `Right2Solve.com` JSON feed (`data/right2solve_errata_feed.json`), strategic playbooks (`docs/`), and an AMS-LaTeX white paper (`paper/main.tex` -> `dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf` + clean-room `dist/arxiv_submission.tar.gz`).

## Build Standard v1.2.0 Hard Rules (`R1`–`R8`)
- **R1–R3:** Zero commit/push friction. Commit straight to `main`. No branch protection, no mandatory commit/tag GPG signing blocking local commits, no git hooks, no blocking CI gates; `.github/workflows/ci.yml` is strictly informational.
- **R4:** No Dependabot, no Renovate, no PR templates, no `.github/copilot-instructions.md`.
- **R5–R6:** Never fabricate metrics, counts, citations, DOIs, axiom outputs, or test passes. Every claim must match executed outputs on the current tree.
- **R7:** Classify every audit finding as exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- **R8:** Precedence: Owner instruction -> `R1`–`R8` -> Build Standard v1.2.0 / Playbook v1.3 -> ecosystem conventions.

## Author & Legal Hygiene
- **Author / Copyright Holder:** `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
- **Never** assert `"0thernes LLC"` as a legal affiliation or copyright holder. Use `Right2Solve` (`Right2Solve.com`) as the LTS audit program and `0thernes` strictly as lab / GitHub handle.
- **Dual License:** Code under `Apache-2.0` (`LICENSE` + Section 4(d) `NOTICE`); manuscripts, PDFs, figures, outreach, datasets, and docs under `CC-BY-4.0` (`LICENSE-DOCS`).

## One-Word Commands (`justfile`)
- `just lean` — Run all 6 independent Lean 4.35.0 kernels + `VerifyAxioms.lean` + 3 tamper gates.
- `just oracles` — Build and cross-check all 9 polyglot & quantum stacks (`898c7cd80bcb3456`).
- `just paper` — Compile `paper/main.tex` with Tectonic and clean-room verify `dist/arxiv_submission.tar.gz`.
- `just test` — Run full `pytest` verification suite.
- `just audit` — Run `scripts/Audit-Repo.ps1`, `repo.yaml` JSON schema validation, and axiom sync check.
- `just all` — Run full end-to-end verification (`python scripts/verify_all.py`).

## Formal Invariants
- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, `@[implemented_by]`, or custom `axiom` in any non-Challenge Lean module (`Challenge.lean` and `PalomarChallenge.lean` are intentional `sorry` signature specifications excluded from `defaultTargets`).
- `lean/VerifyAxioms.lean` must report zero forbidden axioms and **zero `Classical.choice`** across all 38 audited theorems (`[]` or strict subset of `[propext, Quot.sound]`).
