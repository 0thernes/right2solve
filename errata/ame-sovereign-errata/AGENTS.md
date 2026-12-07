# AGENTS.md — Canonical Agent Instructions (`lts-errata-ame-sovereign`)

## Purpose
This repository (`lts-errata-ame-sovereign`, v1.0.0) delivers:
1. A reproducible, commit-pinned three-site forensic errata audit of `lefttosolve.com`, `wiki.lefttosolve.com`, and `github.com/lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`, 2026-12-06), frozen in `data/lts_audit_metrics.json`.
2. A zero-Mathlib Lean 4.35.0 sovereign core (`lean/LTSAudit/`, 95 theorems across 14 files, verified across 6 independent kernels: `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) repairing all 5 audited LTS `"confirmed"` problems (`MO-107437`, `MO-298064`, `OEIS A357127`, `MO-331165`, `MO-217457`), certifying the 6-qubit 5-wheel graph state `|W_5>` as an exact `AME(6, 2)` perfect tensor, and proving abstract Lean 4 lexer DFA soundness.
3. An 8-file Lean 4.33.1 Mathlib + `FormalConjectures` bridge (`lean-bridge/`) discharging all 4 currently unsolved `OpenQuantumProblem35` `R1.H2` reduction steps (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`) and providing drop-in non-degenerate repairs for all 5 audited problems (including a universal proof of Bouras Conjecture 1 for OEIS A357127).
4. An 11-engine classical polyglot & quantum differential verification stack (`rust/`, `zig/`, `c/`, `cpp/`, `asm/`, `stack/`, `eshkol/`, `reference/`, `tests/`) strictly outside the Lean trust base.
5. A publication-grade AMS-LaTeX working preprint (`paper/main.tex` -> `dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf` + `dist/arxiv_submission.tar.gz`) and polite constructive GitHub issue / email drafts (`outreach/`).

## Build Standard v1.2.0 Hard Rules (`R1`–`R8`)
- **R1–R3:** Zero commit/push friction. Commit straight to `main`. No branch protection, no commit/tag GPG signing, no git hooks, no blocking CI gates; CI is strictly informational.
- **R4:** No Dependabot/Renovate, no PR templates, no Copilot instructions.
- **R5–R6:** Never fabricate metrics, counts, citations, axiom outputs, or test passes. Every number must come from an executed command on the current tree.
- **R7:** Classify every audit finding as exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- **R8:** Precedence: Owner instruction -> `R1`–`R8` -> Build Standard v1.2.0 / Playbook v1.3 -> ecosystem conventions.

## Author, Legal & Responsible Disclosure Hygiene
- **Author / Copyright Holder:** `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`, `https://0thernes.art`).
- **Dual License:** Code under `Apache-2.0` (`LICENSE`); manuscripts, PDFs, outreach, datasets, and docs under `CC-BY-4.0` (`LICENSE-DOCS`).
- **Responsible Disclosure:** NEVER commit weaponized third-party security bypass payloads into this public repository. Keep private GHSA drafts strictly outside this repo per LTS `SECURITY.md`.

## One-Word Commands (`justfile`)
- `just lean` — Build Lean 4.35.0 core (`--wfail`) and run all 6 kernels + Palomar + tamper gate.
- `just bridge` — Verify all 8 Lean 4.33.1 Mathlib + `FormalConjectures` bridge files.
- `just stack` — Build and run all 11 classical polyglot & quantum differential engines.
- `just test` — Run `pytest` falsifiable, differential, and privacy-leak tests.
- `just paper` — Generate Okabe-Ito figures and compile `paper/main.tex` with Tectonic.
- `just harden` — Run the 3x1,000 indexed hardening suite (`scripts/harden_3x1000.py`).
- `just all` — Run full end-to-end verification (`scripts/verify_all.py`).
