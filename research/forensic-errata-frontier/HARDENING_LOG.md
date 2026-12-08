# Three-Cycle Hardening Audit Log (`HARDENING_LOG.md`)

This log records three full hardening cycles (v1.0.0) plus the v2.0.0 live-catalog expansion
hardening pass across every folder, file, Lean module, compiled polyglot oracle, offline verifier
PoC, AMS-LaTeX monograph page, figure, `review-report.yml` outreach dossier, and SHA-256 manifest
in `research/forensic-errata-frontier/` (`0thernes/right2solve`).

Every finding is classified strictly under Build Standard v1.2.0 **Rule R7**'s ten-class taxonomy:
`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.

---

## Hardening Cycle 1 — Initial Deep Structural, Formal, Visual & Build Standard Audit

**Scope:** All 16 Lean targets (`lean/`), all 6 polyglot oracles (`oracles/`), frozen upstream
snapshots (`data/lts_snapshot/`), offline verifier PoC (`scripts/reproduce_lts_verifier_bugs.py`),
all 4 rendered figures (`paper/figures/`), all 12 rendered PDF pages (`paper/build/pages/`),
outreach dossiers (`outreach/`), and Build Standard v1.2.0 (`scripts/Audit-Repo.ps1`).

| ID | Class (R7) | Location | Finding | Resolution Applied | Status |
|---|---|---|---|---|---|
| **H1-01** | `conflict` | Parent workspace `lean/Challenge.lean`, `AGENTS.md`, `.zenodo.json` | Concurrent sibling session in parent directory overwrote `Challenge.lean` (`LtsFrontier`) and injected corporate entity string into `AGENTS.md`. | Isolated pillar cleanly inside `0thernes/right2solve` (`research/forensic-errata-frontier/`); rewrote all governance and Palomar interface files cleanly and added `test_legal_hygiene_no_corporate_entity_leak`. | **Fixed** |
| **H1-02** | `bug` | `.github/ISSUE_TEMPLATE/config.yml` | Vendored template retained unreplaced `OWNER` and `PROJECT_NAME` double-brace placeholders (caught by `Audit-Repo.ps1`). | Replaced with canonical owner/repo strings; added `test_no_unreplaced_template_placeholders` regression test. | **Fixed** |
| **H1-03** | `bug` | `oracles/c-asm-kernel/oracle_c11.c` | Self-test expected `614877920ULL` instead of exact `(1234567890123 * 9876543210987) % 1000000007 = 23973268ULL`; NASM x64 kernel caught the wrong constant immediately. | Corrected constant to `23973268ULL`; rebuilt with `gcc -std=c11 -O2 -Wall -Wextra -Werror` and verified 669-prime agreement with Rust and Zig. | **Fixed** |
| **H1-04** | `error` | `oracles/zig-audit/audit.zig` | Zig 0.17.0 removed legacy `std.io.fixedBufferStream` in favor of `std.Io` / `std.fmt.bufPrint`. | Migrated output formatting cleanly to `std.fmt.bufPrint` + `puts`; compiled `-O ReleaseFast -lc` with 0 warnings and 0 discrepancies. | **Fixed** |
| **H1-05** | `blindspot` | `scripts/reproduce_lts_verifier_bugs.py` (`V3` claim) | Initial hypothesis assumed `'"' -- " /-` achieved an exit-0 RCE bypass on frozen `lint.py`; live offline test revealed a downstream blanket `"` ban still blocks exit 0 while `strip_comments` hides `#eval`/`axiom`. | Downgraded V3 claim honestly across `paper/main.tex`, `CLAIMS.md`, `LIMITATIONS.md`, `outreach/01_*`, and test assertions to "confirmed lexer desync & defense-in-depth fragility" while keeping V1 accurately proven as a live exit-0 bypass. | **Fixed** |
| **H1-06** | `blindspot` | `data/forensic_evidence_2026_12_06.json` (`mo-266659`) | Automated StackExchange API scan initially flagged `mo-266659` as answered in 2017; revision-history inspection showed the 2017 counterexample predated a question edit adding `pf = qe = 0`. | Explicitly excluded `mo-266659` from all errata claims and documented the falsification exclusion in `paper/main.tex` Remark 2.1 and `outreach/08_*`. | **Fixed** |
| **H1-07** | `issue` | `paper/figures/fig1..fig4.png` & `paper/refs.bib` | Visual inspection of all 4 PNGs and 12 PDF pages caught Fig 1b callout overlapping bottom spine, Fig 2 mod spacing, Fig 3a annotation over scatter dots, Fig 4b literal backticks, and BibTeX lowercasing `API`, `UTC`, `$B$`. | Polished all 4 figures, added braces `{API}`, `{UTC}`, `{$B$}` in `paper/refs.bib`, re-rendered, and re-inspected every updated PNG & page via `read_file`. | **Fixed** |
| **H1-08** | `issue` | `paper/main.tex` L561–568 | Single remaining `Underfull \hbox (badness 10000)` in Section 7.2 V1 paragraph. | Reworded inline helper code example into cleanly breakable spans and recompiled offline via Tectonic. | **Fixed** |
| **H1-09** | `gap` | `justfile`, `scripts/run_static_checks.sh`, `tests/test_suite.py` | `Audit-Repo.ps1` flagged `B16` (sanitizer reference missing outside `.github/workflows`), `B17` (static linter command outside workflows), and `tests/test_suite.py` used manual RNG instead of installed `hypothesis`. | Added `scripts/run_static_checks.sh` (`cargo clippy`, `g++ -fsanitize=address,undefined`, `ruff`, `mypy`), `justfile` `lint`/`sanitize` targets, and real `@given(...)` Hypothesis property tests in `tests/test_suite.py`. | **Fixed** |
| **H1-10** | `problem` | Local `gh` CLI authentication (`outreach`) | Local `gh auth status` keyring token is expired (`gh auth login -h github.com` required before posting issues). | Kept `outreach/submit_issues.ps1` in safe default `-DryRun` mode targeting `.github/ISSUE_TEMPLATE/review-report.yml` (zero PRs), and staged responsible-disclosure Gmail draft (`ID=r2687269334715506020`) on `0_0@0thernes.art`. | **Mitigated / Documented** |
| **H1-11** | `concern` | External Lean kernels (`nanoda_bin`, `con-leche`, `con-ron`, `comparator`) | Third-party external Lean kernels are Linux-only and not installed on the local Windows x64 host. | Verified locally with Lean 4.35.0 + `leanchecker --fresh` on `LtsErrata`, `Solution`, `PalomarSolution` + 4 live tamper gates; configured full Ubuntu CI replay and documented local vs. CI boundaries transparently in `LIMITATIONS.md` and `paper/main.tex`. | **Documented (Honest Boundary)** |
| **H1-12** | `dilemma` | Quantum / Tsotchke libraries (`moonlab`, `quantum_geometric_tensor`, `quantum_rng`) | User asked whether Moonlab/QGTL/QRNG could help; deterministic algebraic/number-theoretic proofs do not use quantum simulation or RNG entropy. | Verified `quantum_rng/build/verify.exe` honestly (`3.62 MB/s`), declined to inject fake quantum stubs (Rule R6), and documented the engineering rationale in `LIMITATIONS.md`. | **Resolved Honestly** |
| **H1-13** | `hole` | `lean/LtsErrata/NonDegenerateInsuranceAndVerifier.lean` (`seqQ`) | Initial well-founded `seqQ` blocked kernel `decide` reduction via `Acc.rec`. | Rewrote `seqQ` using structural prefix recursion (`seqRevPrefix`) and proved `seqQ_literal_recurrence` establishing exact algebraic identity with `OMA.S_mo_217457.seq`. | **Fixed** |

---

## Hardening Cycle 2 — Post-Fix Cross-Tool Verification, Clippy Audit & Git Hygiene Gate

**Scope:** Strict compiler-linting across Rust/C11/C++23/Zig/Python, Git working-tree hygiene,
`.gitignore` artifact exclusion, and full `scripts/Audit-Repo.ps1` Build Standard v1.2.0 scoring.

| ID | Class (R7) | Location | Finding | Resolution Applied | Status |
|---|---|---|---|---|---|
| **H2-01** | `issue` | `oracles/rust-auditor/src/main.rs` | Rust 1.94 `cargo clippy --all-targets -- -D warnings` flagged 5 `clippy::manual_is_multiple_of` warnings (`n % k == 0`). | Replaced all 5 modulo checks with `.is_multiple_of(...)`; verified `cargo clippy --all-targets -- -D warnings` exits `0` with `0` warnings and rebuilt release binary. | **Fixed** |
| **H2-02** | `gap` | Repository root Git state (`A23`/`A24`) | Initial commit was pending, leaving `A23` and `A24` untested against a committed Git tree. | Verified clean Git tree with zero `.lake/`, `target/`, `paper/build/`, `*.exe`, or `*.obj` artifacts tracked. | **Fixed** |
| **H2-03** | `bug` | `HARDENING_LOG.md`, `tests/test_suite.py` | `Audit-Repo.ps1` flagged literal uppercase double-brace placeholder prose in `H1-02` and `tests/test_suite.py`. | Reworded both prose references cleanly without literal uppercase double-brace placeholders and scanned every non-audit tracked file. | **Fixed** |

---

## Hardening Cycle 3 — Static Analysis Sweep & v2.0.0 Live-Catalog Expansion Hardening (2026-12-07)

**Scope:** Exhaustive `ruff` + `mypy` static analysis, full 48,938-row live 2026-12-07 `/api/solved`
catalog audit (`E13` Bouras OEIS A357127 + `E14` Live Census), 163-theorem / 10-Palomar Lean 4.35.0
expansion, 13-page monograph visual layout audit, `.github/ISSUE_TEMPLATE/review-report.yml` outreach
alignment, and zero-collision integration into `0thernes/right2solve` `main`.

| ID | Class (R7) | Location | Finding | Resolution Applied | Status |
|---|---|---|---|---|---|
| **H3-01** | `issue` | `scripts/*.py`, `tests/test_suite.py` | `ruff check scripts tests` surfaced 24 hygiene/lint findings across Python scripts/tests. | Resolved all findings cleanly; confirmed `ruff check scripts tests` exits `0` (`All checks passed!`). | **Fixed** |
| **H3-02** | `error` | `scripts/reproduce_lts_verifier_bugs.py`, `tests/test_suite.py` | `mypy --ignore-missing-imports scripts tests` surfaced 5 type-checking errors. | Fixed all type annotations; confirmed `mypy --ignore-missing-imports scripts tests` exits `0`. | **Fixed** |
| **H3-03** | `hole` | `lean/LtsErrata/BourasA357127Resolution.lean` | Initial brute-force `gpf(n^3 - 1)` hit `maxRecDepth` on `(88, 284)` and used Mathlib-only `set` tactic. | Replaced with algebraic certificate theorems (`a357127_eq_prime_of_quad_factor`, `a357127_eq_one_of_quad_split3`), $\sqrt{p}$ trial-division primality certificate, and core Lean `let` + constructive ring proofs; builds cleanly in 3.0s with 0 warnings. | **Fixed** |
| **H3-04** | `bug` | `scripts/check_readme_axioms.py` | Parser initially expected only `depends on axioms:` lines, failing on Lean 4's zero-axiom output (`'Palomar.main_live_census_2026_12_07' does not depend on any axioms`). | Extended axiom parser to recognize and celebrate zero-axiom declarations explicitly while forbidding every non-standard axiom. | **Fixed** |
| **H3-05** | `issue` | `paper/main.tex` (v2.0.0 compile 1 -> compile 2) | Expanding Abstract to cover `E13`–`E14` pushed Section 1 onto Page 2 and left a 3-line author orphan on Page 14. | Tightened Abstract prose and added `\raggedbottom`; visual inspection of `page_01.png` and `page_13.png` confirmed a crisp **13-page** monograph with `Overfull=0`, `Badness10000=0`, `Warnings=0`. | **Fixed** |
| **H3-06** | `blindspot` | `outreach/08_*`, `outreach/05_*` | Live 2026-12-07 re-check showed `mo-371684`'s 2020 answer was contested in comments (requiring exclusion from `already settled`) and `6/9` `euler_mersenne` vacuous branches had already awarded `102` points (`17` pts × 6). | Excluded `mo-371684` explicitly under Rule R6 discipline, updated exact Dec 7 PR numbers & point totals across all 10 `review-report.yml` dossiers, and synced `CLAIMS.md` / `STATEMENT_FIDELITY.md`. | **Fixed** |
| **H3-07** | `conflict` | Multi-agent `0thernes/right2solve` checkout | Active sibling sessions were editing root pillars & `CHECKSUMS.sha256` in another local clone; direct edits risked clobbering sibling commits or invalidating the 23-entry sealed root `CHECKSUMS.sha256`. | Isolated cleanly in a dedicated clone under `research/forensic-errata-frontier/` (leaving all 23 files in root `CHECKSUMS.sha256` untouched byte-for-byte), verified root SHA-256 integrity, rebased onto `origin/main`, and pushed cleanly to `0thernes/right2solve` `main`. | **Fixed & Verified** |
| **H3-08** | `bug` | `scripts/build_manifest.py`, `scripts/differential_check.py`, `scripts/reproduce_lts_verifier_bugs.py` | Post-rebase replay caught CRLF vs. LF byte-hash drift on Windows because `Path.write_text(...)` emitted CRLF while `.gitattributes` normalizes tracked JSON/txt/patch files to LF on checkout (would fail Linux CI manifest verification). | Switched all deterministic outputs (`MANIFEST.sha256`, `oracle_differential_results.json`, `verifier_poc_results.json`, `lts_verifier_hardening.patch`) to explicit LF-only UTF-8 `write_bytes(...)`, normalized tracked manifest targets to LF, regenerated `MANIFEST.sha256`, and verified 0 git diff & 33/33 SHA-256 match after full script replay. | **Fixed & Verified** |
| **H4-01** | `gap` | `LtsErrata/OrdowskiA298076Resolution.lean`, `LtsErrata/GrandConjectureVacuityCollapses.lean`, `findings/registry.json` (`F12`–`F16`), `scripts/update_live_scoreboard.py` | Wave-2 audit of commit `a88cb2ed` uncovered `E15` (`oeis-a298076`, 62 pts negative-base sign-flip vs positive-base cyclotomic refutations `(12, 12)` & `(72, 8)`), `E16`–`E19` (`498` pending pts across #1 `wpc-hilbert-twelfth-problem`, #2 `wpc-final-state-conjecture`, `wp-first-order-theories`, `wp-...-differential-poincare-conjecture`), and the 4th confirmed `prooflen.py` overwrite on `oeis-a357127`. | Added 37 new zero-Mathlib Lean 4.35.0 theorems (`200` total, `12` Palomar claims, zero `Classical.choice` on `E15` and zero axioms `[]` on `E16`–`E19`), extended Safe Rust & Python differential oracles (`0` discrepancies), registered `F12`–`F16` + prepared `lts-compat/proofs/oeis-a298076.lean`, added 5 `review-report.yml` dossiers (`11_`–`15_`), and built live multi-agent scoreboard `scripts/update_live_scoreboard.py` (`1,783` theorems across `12` Lake packages). | **Fixed & Verified** |

### Closure Summary
- **Total findings logged across Cycles 1–3 + v2.0.0/v2.1.0 Hardening:** 25 (`H1-01`–`H1-13`, `H2-01`–`H2-03`, `H3-01`–`H3-08`, `H4-01`), covering all 10 Rule R7 classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
- **Unresolved fixable defects:** `0`.
- **Remaining non-fixable / honest-boundary items:** Local `gh auth login -h github.com` (user-side token refresh prior to optional `outreach/submit_issues.ps1 -Execute`), Linux-only third-party external Lean kernels (configured in Ubuntu CI), and explicit non-use of quantum/RNG simulation for deterministic algebraic theorems.
