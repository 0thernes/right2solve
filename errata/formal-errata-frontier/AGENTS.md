<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AGENTS.md — Canonical Agent Instructions (`lts-formal-errata-frontier`)

## Purpose
This repository (`lts-formal-errata-frontier`, v1.0.0) delivers:
1. A reproducible, SHA-256-locked, commit-pinned three-site forensic errata audit of `lefttosolve.com`, `wiki.lefttosolve.com` (commit `bbb6516520f25cab040f7d79443838f3ec29202c`), and `github.com/lefttosolve2/open-math-agents` (commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`), plus linked external user repositories (`E1`–`E9`).
2. A linked seven-module, zero-Mathlib, zero-`Classical.choice` (`[propext, Quot.sound]` or axiom-free) Lean 4.35.0 formalization (`lean/LTSFormalErrata/`) verified across all six independent Lean 4 kernels (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `leanexport` -> `nanoda_bin`, `con-leche --verified`, `con-ron --verified`) plus Palomar Comparator targets (`Challenge`/`Solution`, `PalomarChallenge`/`PalomarSolution`) and a live negative tamper check.
3. Six independent compiled/executed computational verification engines in Safe Rust (`#![forbid(unsafe_code)]`), Zig 0.17, ISO C11, x86-64 Assembly, C++20, and Eshkol, plus an exact Python reference oracle and a tested upstream patch (`scripts/lts_lint_patch.py`) for `open-math-agents/tools/lint.py`.
4. Live Tsotchke quantum verification (`Moonlab` WASM statevector replay, `QGTL` Fubini-Study geometric metric, and a pre-registered 64-batch paired `QRNG` vs deterministic PRNG statistical control).
5. Collegial, commit-pinned academic errata outreach dispatches (`outreach/`) and a publication-grade AMS-LaTeX monograph (`paper/main.tex` -> `dist/Donahue_2026_lts_formal_errata_frontier.pdf`).

## Build Standard v1.2.0 Hard Rules (`R1`–`R8`)
- **R1–R3:** Zero commit/push friction. Commit straight to `main`. No branch protection, no commit/tag GPG signing, no git hooks, no blocking CI gates; CI is strictly informational.
- **R4:** No Dependabot/Renovate, no PR templates, no Copilot instructions.
- **R5–R6:** Never fabricate metrics, counts, citations, axiom outputs, or test passes. Every number must come from an executed command on the current tree. Explicitly separate machine-checked theorems, executable polyglot checks, numerical approximations, and open conjectures.
- **R7:** Classify every audit finding as exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
- **R8:** Precedence: Owner instruction -> `R1`–`R8` -> Build Standard v1.2.0 / Playbook v1.3 -> ecosystem conventions.

## Author & Legal Hygiene
- **Author / Copyright Holder:** `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
- **Dual License:** Code under `Apache-2.0` (`LICENSE`); manuscripts, PDFs, outreach dispatches, datasets, and documentation under `CC-BY-4.0` (`LICENSE-DOCS`).

## One-Word Commands (`justfile` / `scripts/`)
- `just lean` — Clean Lean 4.35.0 build, `VerifyAxioms.lean`, all 6 independent kernels, and live negative tamper check.
- `just polyglot` — Build and run Safe Rust, Zig, ISO C11 + x86-64 Assembly, C++20, Eshkol, and Python exact reference oracles.
- `just quantum` — Run Moonlab WASM replay, QGTL differential geometry check, and paired QRNG statistical control.
- `just test` — Run `pytest` falsifiable, negative, Hypothesis property, differential parity, and mutation tests.
- `just paper` — Verify citations, generate vector figures, and compile `paper/main.tex` via Tectonic (0 undefined refs, 0.00 pt overfull hboxes).
- `just harden` — Run 3 full cycles x 1,000 programmatic hardening checks (`scripts/harden_3x1000.py`).
- `just audit` — Run `scripts/Audit-Repo.ps1`, `repo.yaml` JSON Schema validation, and `scripts/check_readme_axioms.py`.

## Invariants
- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, `@[implemented_by]`, or custom `axiom` in any Lean proof module (`lean/Challenge.lean` and `lean/PalomarChallenge.lean` contain intentional `sorry` challenge specifications only and are excluded from `defaultTargets`).
- `lean/VerifyAxioms.lean` must report zero forbidden axioms and zero `Classical.choice` across all exported theorems (`[]` or strictly subset of `[propext, Quot.sound]`).
- Never commit `.tmp_audit/`, secrets, or absolute local machine paths.
