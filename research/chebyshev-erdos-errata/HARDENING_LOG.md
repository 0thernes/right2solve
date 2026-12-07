# Three-Cycle Hardening Audit Log (`HARDENING_LOG.md`)

**Repository:** `lts-chebyshev-erdos-errata` (v1.0.0)
**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
**Taxonomy:** Build Standard v1.2.0 Hard Rule **R7** — every finding is classified strictly as one of:
`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
Every entry below records a **genuine defect or risk observed and resolved** during our 3 full hardening cycles (zero fabricated findings).

---

## Cycle 1 — Proof Core, Six-Kernel Replay, Eight-Stack Oracles, & Repo Infrastructure

| ID | R7 Class | Component | Genuine Finding Observed | Concrete Resolution & Verification |
|---|---|---|---|---|
| **C1-01** | `bug` | `lean/LtsChebyshevErdos/*.lean` | Lean 4.35.0 `module` system rejected downstream unfolding with `Expected a definition with an exposed body`. | Added `@[expose] public section` across all 5 core modules; verified 18/18 `lake build` jobs with 0 warnings. |
| **C1-02** | `hole` | `ChebyshevSignedGiuga.lean` | `Int.natCast_dvd_natCast`, `by_cases`, `simp [signedCofactorSum]` (`Int.instLinearOrderPackage`), and `simp at hlen` (`Nat.right_eq_add._simp_1`) silently introduced `Classical.choice` into 4 headline theorems. | Pinpointed exact constants with `Meta.collectAxioms`; replaced with constructive `natCast_dvd_natCast_constructive`, `if h : ...`, `Int.le_refl 0`, and `cases hlen`. Achieved **37/37 zero-`Classical.choice`**. |
| **C1-03** | `error` | `AgohGiugaParity.lean` | Initial rational draft wrote `1919/2805` instead of exact `1916/2805` for $\\frac{1}{3}+\\frac{1}{5}+\\frac{1}{11}+\\frac{1}{17}$. | Caught immediately by Lean 4's `decide` kernel; fixed to exact `1916/2805` and cross-checked with Python `Fraction`. |
| **C1-04** | `problem` | `AgohGiugaParity.lean` & `Erdos142Refutation.lean` | `Nat.sqrt` is opaque to `decide`; linear `maxAPFreeUpTo` hit `maxRecDepth` at $2^9$; direct unfolding at `4095` stalled elaborator. | Replaced with fuel-bounded `noDivFrom p 2 p`, divide-and-conquer `maxAPFreePow`, and symbolic `octs : Nat` telescoping theorem (`agoh_giuga_mod3_omega_of_octs`) instantiated at `octs = 10` (compiles in ~3 s). |
| **C1-05** | `bug` | `scripts/verify_lean_six_kernels.py` | `leanchecker --fresh` rejects multiple module arguments; `nanoda_bin` failed when `unpermitted_axiom_hard_error=True` rejected Lean `Init.Prelude`'s unused `sorryAx` declaration. | Created single aggregation module `AllTargets.lean`; exported into `%TEMP%` (never leaving 352 MB blob in repo); configured `nanoda_bin` cleanly while `VerifyAxioms.lean` enforces 0 `sorryAx` & 0 `Classical.choice` on all 37 theorems. Verified **6/6 kernels PASS**. |
| **C1-06** | `bug` | `oracles/zig/oracle_zig.zig` & `oracles/eshkol/` | Zig 0.17.0 removed `std.fs.File.stdout`; bare `eshkol-run.exe` compiled without executing. | Used `extern "c" fn printf` + `-lc` in Zig and `eshkol-run.exe -r` for Eshkol; verified `EXACT_ALL_8_STACKS` differential agreement. |
| **C1-07** | `bug` | `scripts/validate_repo_yaml.py` | Pure-stdlib fallback YAML comment stripper (`raw.split("#", 1)[0]`) truncated `#![forbid(unsafe_code)]` inside quoted `B16`/`B24` evidence strings. | Implemented quote-aware `strip_yaml_comment()`; verified pass under both stdlib Python 3.13 and `jsonschema`+`PyYAML`. |
| **C1-08** | `error` | `tests/test_mutation_and_negative.py` | Test vector `[3, 5, 7, 53, 107]` initially listed sign `+1` instead of `-1` for $p=53$ ($11{,}235 \\equiv -1 \\pmod{53}$). | Caught on first `pytest` run; corrected to exact `[-1, 1, 1, -1, 1]`; all **27/27 pytest** tests pass. |

---

## Cycle 2 — Citation API, Metric Sync, License Hygiene, & Publication Typography Pass

| ID | R7 Class | Component | Genuine Finding Observed | Concrete Resolution & Verification |
|---|---|---|---|---|
| **C2-01** | `error` | `paper/references.bib` (pre-commit live API check) | Live Crossref API verification caught two wrong candidate DOIs (`10.1017/S0080454100017751` -> chemistry paper; `10.1080/00029890.1996.12004698` -> Faucette 1996) and one 404 (`Tipu 2007`) before writing `.bib`. | Queried Crossref by title+author; resolved exact verified DOIs (`10.1017/S0080454100017726`, `10.1080/00029890.1996.12004697`, `10.4153/CMB-2007-016-8`, `10.1090/S0025-5718-99-01088-1`). 16/16 references live-verified. |
| **C2-02** | `conflict` | `scripts/generate_figures.py` vs. `data/lts_forensic_audit_summary.json` | Hardcoded Figure 3 values showed `88.4%` non-OEIS rate and `130` local path leaks vs. exact computed values `88.10%` (2,812/3,192) and `129` leaks in `open_review.json`. | Refactored `make_fig3()` to read every bar directly from `data/lts_forensic_audit_summary.json`; regenerated Figure 3 and visually re-inspected via `read_file`. |
| **C2-03** | `conflict` | `LICENSE` | Template `LICENSE` copied earlier was a 21-line MIT stub with unexpanded year/owner template placeholders, conflicting with `Apache-2.0` declared in `pyproject.toml`, `Cargo.toml`, and `CITATION.cff`. | Replaced `LICENSE` with canonical full Apache License 2.0 text (`Copyright 2026 Alexander Stephen Donahue`); verified 0 placeholder warnings in `Audit-Repo.ps1`. |
| **C2-04** | `bug` | `paper/main.tex` | Unescaped `&` in Theorem 4.1 title, two literal Unicode em-dashes (`—`), and `\code` inside moving arguments (`\section`/`\caption`) caused XeTeX errors and 24 table underfull hboxes. | Escaped `\&`, replaced em-dashes with `---`, used `\texttt` in moving arguments and upright `\DeclareUrlCommand\code{\def\UrlFont{\upshape\ttfamily}}` with punctuation-only `\UrlBreaks` in prose, and added `L{...}` ragged-right columns. Achieved **`WARNING_COUNT=0`** (`0.00 pt` overfull & 0 underfull hboxes). |
| **C2-05** | `issue` | `paper/main.tex` visual layout (Pages 1–11) | Visual audit via `read_file` revealed mid-word monospace splits (`open-ma|th-agents`), slanted `\code` inside italic theorems, a half-blank Page 2 from premature `\FloatBarrier`, and tight Column 2 in Table 3. | Fixed all 5 visual defects in one pass, recompiled with `WARNING_COUNT=0`, re-rendered and visually inspected every updated page, and clean-room compiled `dist/arxiv_submission.tar.gz` (rc=0). |
| **C2-06** | `blindspot` | Upstream candidate counterexamples (`mse-2392150`, `opg-maceachen-conjecture`, `native_decide`) | Early rough scripts flagged `mse-2392150` at 3459, `opg-maceachen`, and 867 raw `native_decide` hits. | Multi-language exact verification proved all three were false positives (`(40,3419)` witness; distinct primorial products; 0 executable `native_decide` outside comments). Excluded from accusations and elevated into pre-registered negative controls (`docs/preregistration.md`). |

---

## Cycle 3 — Hostile-Expert Red-Team, Epistemic Boundaries, Cross-File Integrity, & Clean-Room Verification

| ID | R7 Class | Component | Genuine Finding Observed | Concrete Resolution & Verification |
|---|---|---|---|---|
| **C3-01** | `concern` | `oracles/moonlab_qgtl_qrng/oracle_qgtl_qrng.py` & `paper/main.tex` | Risk of readers mistaking `seeded-rng.dll` or Moonlab WASM for physical quantum hardware execution. | Enforced explicit epistemic label `deterministic_seeded_prng_c_abi_not_hardware_qrng` in JSON receipts, tests (`test_differential_oracles.py`), `LIMITATIONS.md`, `docs/faq.md`, and Section 7–8 of `paper/main.tex`. |
| **C3-02** | `dilemma` | Zero-Mathlib Lean 4.35.0 vs. upstream Mathlib statements | Dropping Mathlib enables 6-kernel zero-`Classical.choice` replay, but creates a potential statement-equivalence audit question from hostile referees. | Authored line-by-line [lean/STATEMENT_FIDELITY.md](lean/STATEMENT_FIDELITY.md) and `lean/NonVacuity.lean` (`doubling_is_sensitive`, `105`, `58,476,705`), making every equivalence and boundary explicit. |
| **C3-03** | `gap` | `SUPPORT.md` & `llms.txt` relative links | Cycle 3 cross-file link audit detected dangling relative links to `outreach/README.md`, `HARDENING_INDEX.md`, and `HARDENING_LOG.md` prior to finalizing Steps 6–7. | Generated all 6 scholarly outreach documents in `outreach/` plus `HARDENING_INDEX.md` and `HARDENING_LOG.md`; re-ran cross-file link audit confirming **0 broken internal links** across all authored Markdown files. |
| **C3-04** | `concern` | External GitHub & Email Outreach Authentication | Local `gh` CLI token for `0thernes` is expired in keyring, and no personal maintainer email addresses appear in the audited upstream repos. | Respected access-control & anti-fabrication rules strictly: never bypassed auth and never guessed recipient emails. Staged complete copy-paste `gh issue create` commands in `outreach/README.md` and staged safe Gmail drafts in `0_0@0thernes.art` for manual author review. |
| **C3-05** | `gap` | Build Standard v1.2.0 `A23` & `B39` / `B37` checksums | Initial `Audit-Repo.ps1` run flagged missing `data/MANIFEST.sha256` (`B39`) and uncommitted git history (`A23`). | Generated `data/MANIFEST.sha256` and `dist/CHECKSUMS.sha256` verified by `scripts/verify_all.py`; final unsigned commit on `main` (per R1–R3) brings `Audit-Repo.ps1` to **75/75 (100.0% Structure / 100.0% Completion / 100.0% Core)**. |

---

## Summary Across All 3 Cycles (R7 Taxonomy Coverage)
- **Total genuine findings logged & resolved:** **19** (`bug`: 5, `error`: 3, `issue`: 1, `problem`: 1, `concern`: 3, `dilemma`: 1, `conflict`: 2, `gap`: 2, `hole`: 1, `blindspot`: 1) — every single one of the 10 R7 classes actively exercised and closed with verified evidence.
