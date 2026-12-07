# Three-Cycle Hardening Audit Log (`HARDENING_LOG.md`)

Every defect encountered across the construction and 3 full hardening cycles of `lts-epistemic-collapse-frontier` (`v1.0.0`) is recorded below with its exact Build Standard v1.2.0 **Rule R7** class (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`), root cause, fix, and executed verification evidence.

---

## Cycle 1 — Structural, Formal Axiom, Patch & Build Standard Hardening

| ID | Rule R7 Class | Target / Location | Defect Observed | Fix Applied & Executed Verification |
|---|---|---|---|---|
| **H1-01** | `error` | `lean/LtsEpistemic/Link{2,3,4,5}.lean` | Lean 4.35.0 Core lemmas (`Nat.add_eq_right`, `Nat.lt_of_mul_lt_mul_right`, `by_cases`, `omega` on `/ 2` and disjunctions) pulled `Classical.choice` into theorem axiom footprints. | Replaced with decidable `match (inferInstance : Decidable ...)`, `Nat.add_div_right`, `exfalso; omega`, and custom zero-axiom `nat_lt_of_mul_lt_mul_right`. Verified `0 / 38` `Classical.choice` across all 6 independent kernels (`data/verification/six_kernel_report.json`). |
| **H1-02** | `error` | `lean/LtsEpistemic/*.lean` | `lake build --wfail` rejected module docstrings before `import`, deprecated `if_pos`/`dif_pos`, and non-`abbrev` ring instances. | Reordered `import` lines above `/-!`, switched to `↓reduceIte`/`↓reduceDIte` and `abbrev PolyCRing`/`F5_CRing`. Verified `lake build --wfail` exit `0` (`0` warnings, `0` errors). |
| **H1-03** | `bug` | `oracles/rust/src/main.rs`, `oracles/zig/verify_epistemic.zig` | Rust unit test initially expected `4838` Link-4 pairs instead of exact `6519`; Zig 0.15 rejected `[_]u8{0} ** MAX_DEG`. | Updated Rust expectation to exact `6519` (`777,319` triples) and Zig array init to `@splat(0)`. Verified unanimous 4-way FNV-1a64 `898c7cd80bcb3456` across Rust, Zig, C11, C++20. |
| **H1-04** | `issue` | `paper/main.tex`, `scripts/build_paper.py` | Tectonic `-X compile` rejected `--chatter default`, `\code{...}` inside section titles broke bookmarks, and Link 4 title had a `35.5 pt` overfull hbox. | Removed invalid flag, cleaned section headings, tightened Link 4 heading. Verified `overfull_hbox_count: 0`, `max_overfull_pt: 0.0`, `undefined_refs_or_citations: []`, `arxiv_clean_room_compile_ok: true`. |
| **H1-05** | `bug` | `outreach/patches/01_lint_char_literal.patch` | Hand-written hunk header (`+195,18` vs 21 lines) caused `git apply --check` to fail with `corrupt patch at line 25`. | Regenerated all 3 patches directly via `difflib.unified_diff` from the frozen `703e2bea` fixtures and added `test_all_three_outreach_patches_git_apply_cleanly` in `pytest`. Verified `git apply --check` `rc=0` on all 3 patches. |
| **H1-06** | `hole` | `scripts/generate_checksums_and_tsa.py` | Circular self-hash defect: writing `results/tsa_receipt.json` *after* hashing the repo into `CHECKSUMS.sha256` invalidated `tsa_receipt.json`'s recorded checksum on subsequent runs. | Excluded `tsa_receipt.json` from `CHECKSUMS.sha256`, generated `data/MANIFEST.sha256` first, and added `test_checksums_manifest_self_consistent_and_lf_only`. Verified 100% SHA-256 match and live DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`). |
| **H1-07** | `conflict` | `repo.yaml` vs `scripts/Audit-Repo.ps1` | Quoted `status: "done"` strings and misaligned item IDs caused `Audit-Repo.ps1` to ignore manual statuses (initial score `58.1%`, `16` unknown). | Realigned all 90 items (`A01`–`B45`) 1:1 with `scripts/audit-checks.tsv` using unquoted enum statuses, passing both `jsonschema` and `Audit-Repo.ps1`. |
| **H1-08** | `gap` | `README.md`, `justfile`, `.github/`, `docs/`, `UPGRADING.md`, `REPLICATION.md` | Missing concrete Build Standard v1.2.0 artifacts (`A02`–`A04`, `A11`, `A18`, `A20`, `A25`, `A30`, `A35`, `A41`, `A44`, `B01`, `B17`, `B32`, `B36`–`B40`, `B44`, `B45`). | Authored all genuine missing docs, badges, Quickstart/Usage sections, issue forms, 10-class `labels.tsv`, cross-platform informational CI + `SHA256SUMS` + `attest-build-provenance`, `data/MANIFEST.sha256`, and `just reproduce`, while marking inapplicable items honestly `n/a`. |
| **H1-09** | `issue` | `paper/main.{blg,log,pdf}` | Stale LaTeX intermediates sat beside `paper/main.tex` after Tectonic compile. | Cleaned untracked intermediates and confirmed `.gitignore` excludes all LaTeX temporary files while canonical PDF resides at `dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`. |

---

## Cycle 2 — Property-Based Falsification, Static Analysis & Polyglot Lint Hardening

| ID | Rule R7 Class | Target / Location | Defect Observed | Fix Applied & Executed Verification |
|---|---|---|---|---|
| **H2-01** | `bug` | `tests/test_falsifiable_claims.py` | Hypothesis property test (`n_val=0, extra=3`) immediately caught that our Python test used a simplified binomial proxy `C(i, j)*C(j, N)` instead of exact `|L(N+1/2, i, j)|`. | Replaced proxy with exact `fractions.Fraction(numAbs, denAbs)` matching `Link4_HypergeometricPeakErratum.lean`. Verified 200 derandomized Hypothesis examples PASS cleanly (`13 / 13` pytest PASS). |
| **H2-02** | `issue` | `scripts/*.py`, `tests/test_falsifiable_claims.py` | `ruff check scripts tests examples` flagged 19 lints (unused imports, implicit string concatenation, missing `check=False`, blind `except Exception`, unused locals). | Resolved all 19 lints cleanly (narrowed network exception handling, explicit `check=False`, cleaned imports/locals). Verified `ruff check scripts tests examples` exits `0` (`All checks passed!`). |
| **H2-03** | `issue` | `oracles/rust/src/main.rs` | `cargo clippy --all-targets -- -D warnings` flagged 17 pedantic Rust lints (`needless_range_loop`, `erasing_op`, `identity_op`, `manual_is_multiple_of`, `nonminimal_bool`). | Refactored loops to iterators/enumerate, structured witness matrices cleanly, and simplified boolean guards. Verified `cargo clippy --all-targets -- -D warnings` exits `0` AND `scripts/run_polyglot_stack.py` preserves **9 / 9 PASS** and exact FNV-1a64 **`898c7cd80bcb3456`**. |
| **H2-04** | `concern` | Quantum-analog & epistemic claims (`README.md`, `LIMITATIONS.md`, `docs/faq.md`, `paper/main.tex`) | Risk that external readers mistake Moonlab WASM, QGTL C11, or QRNG C11 for quantum hardware or part of the formal Lean trust base, or overread errata as solving grand open conjectures. | Audited all outward-facing text: explicitly preserved `"Not peer reviewed"`, `"0 / 2,000 grand open conjectures retired"`, `"strictly outside the Lean kernel trust base"`, live HTTP `503` on `api/solved`, and Eshkol runtime absence disclosure. |
| **H2-05** | `dilemma` | `repo.yaml` (`A27`, `B15`, `B23`, `B25`, `B28`–`B31`) | Tension between maximizing automated audit score vs. never fabricating tools/tests (e.g., TLA+, Kani, libFuzzer, p-values) that do not fit an offline deductive Lean proof archive. | Enforced Build Standard Rules `R5`–`R6`: marked all 20 genuinely inapplicable items honestly `n/a` with explicit technical notes rather than adding theatrical stubs. |

---

## Cycle 3 — Final Post-Edit Integrity, Blindspot Sweep, Git Identity & Cryptographic Sign-Off

| ID | Rule R7 Class | Target / Location | Defect Observed | Fix Applied & Executed Verification |
|---|---|---|---|---|
| **H3-01** | `blindspot` | `scripts/Audit-Repo.ps1` (`A23: git_identity`) | Before git initialization, `Audit-Repo.ps1` reported `A23: no commits yet` (`69/70`, `98.6%`), and bracketed Windows path `Z:\[Vibe Coded (AI)]\...` can break naive PowerShell scripts lacking `-LiteralPath`. | Verified `Audit-Repo.ps1` uses `-LiteralPath` cleanly throughout, initialized clean repository on `main` (`git init -b main`, Rules `R1`–`R3`), committed all verified artifacts with real author identity (`Alexander Stephen Donahue <0_0@0thernes.art>`), and re-verified `Audit-Repo.ps1` post-commit (`70 / 70 = 100.0%` Structure, `100.0%` Completion, `29 / 29 = 100.0%` Core). |
| **H3-02** | `problem` | Full-tree cross-link, legal-hygiene & post-edit checksum drift | Any final edit to `HARDENING_INDEX.md` or `HARDENING_LOG.md` shifts root `CHECKSUMS.sha256` and DigiCert TSA token. | Executed `python scripts/verify_all.py` **after** writing final `HARDENING_INDEX.md` and `HARDENING_LOG.md`, confirming 0 dead README links, 0 forbidden `"0thernes LLC"` / `"CCNY 4.0"` / `TODO(fill)` strings, `13 / 13` pytest PASS, `ruff` 0 warnings, `clippy` 0 warnings, LF-only `data/MANIFEST.sha256` & `CHECKSUMS.sha256` 100% self-consistent, and fresh DigiCert RFC 3161 TSA token (`CHECKSUMS.sha256.tsr`) prior to final git commit. |

---

## Hardening Closure Summary
- **Cycles Completed:** `3 / 3`
- **All 10 Rule R7 Finding Classes Covered & Audited:** `bug` (3), `error` (2), `issue` (4), `problem` (1), `concern` (1), `dilemma` (1), `conflict` (1), `gap` (1), `hole` (1), `blindspot` (1) — **16 / 16 resolved, 0 unresolved defects**.
