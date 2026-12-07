<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Three-Cycle Comprehensive Hardening Log

Every finding discovered across our three full repository-wide hardening cycles is classified using the exact Build Standard v1.2.0 10-class taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).

## Cycle 1 — Forensic Integrity, Syntax, Encoding, Security Leakage & Baseline Audit (2026-12-06)
Scope: All 106 public files, Lean 4.35.0 proofs, 5 computational engines, LaTeX monograph, `repo.yaml`, and `scripts/Audit-Repo.ps1`.

| ID | Class | Target | Finding | Resolution |
|---|---|---|---|---|
| H1-01 | `bug` | `scripts/extract_lts_evidence.py` | Reduction-step proofs in `open-math-agents` use `.R<k>` filename suffixes rather than `/step-` paths, initially misclassifying 19,353 reduction steps as direct proofs. | Fixed regex classification (`re.search(r"\.R\d+", stem)`); verified exact split `28,460` direct + `19,353` steps = `47,813` proofs and `61` Wikipedia direct proofs. |
| H1-02 | `bug` | `lean/LTSErrataCollapse/OrderInvariantErratum.lean` | Initial `letI : LT (Fin 2)` demo overrode `Fin.instLT` directly instead of demonstrating Lean 4's indirect compound-class shadowing (`LinearOrder -> Preorder -> LT`). | Replaced with exact compound-class hierarchy `CompoundLinearOrder -> CompoundPreorder -> LT`, kernel-verified in Lean 4.35.0 (`e6_lean4_letI_shadowing_demo`). |
| H1-03 | `error` | `engines/rust/src/main.rs` | Unit test expected `129` instead of exact `128` for normalized primitive zeros on `V(x_0)` in `P^2(Q)` at `B = 10`; clippy flagged `not`/`neg` method names. | Verified exact count `128` independently across all 5 languages (`Rust`, `Zig`, `C11`, `C++20`, `Python`) and renamed helper to `negate` (`cargo clippy -- -D warnings` = 0 warnings). |
| H1-04 | `bug` | `paper/main.tex` (Tables 3 & 4) | Visual PDF inspection of page 4 caught `\\` inside `tabularx` cells breaking rows instead of in-cell lines; line 245 had missing Unicode angle-bracket glyphs in `lmmono10`. | Replaced in-cell `\\` with `\newline`, used LaTeX math angle brackets, introduced breakable `\code{...}`, and achieved **0 overfull/underfull hboxes, 0 warnings, 0 missing glyphs** across all 9 visually inspected pages. |
| H1-05 | `bug` | `scripts/Audit-Repo.ps1` | Upstream template's `Test-TextFile` and wildcard `Get-ChildItem` broke on Windows paths containing literal square brackets `[Vibe Coded (AI)]`. | Patched `Test-TextFile` with `Join-Path $Root $f` and `Get-Matches` with `-LiteralPath` + `-Filter`. |
| H1-06 | `issue` | `data/*`, `results/*` (12 files) | Generated JSON/manifest/axiom files used Windows CRLF (`\r\n`) instead of LF (`\n`), risking cross-OS SHA-256 drift. | Enforced `newline="\n"` in `extract_lts_evidence.py` and `run_mutation_check.py`, normalized `results/AXIOMS.txt` to LF, and regenerated `data/MANIFEST.sha256`. |
| H1-07 | `hole` | `justfile` (B16) | Sanitizer commands (`-fsanitize=address,undefined`) existed in CI YAML but not in local `justfile` (`Audit-Repo.ps1` flagged B16). | Added `sanitize` target in `justfile` compiling & running both C11 and C++20 under ASan+UBSan. |
| H1-08 | `gap` | `docs/reviews/`, `llms-full.txt`, git history (`A23`, `B45`) | Baseline `Audit-Repo.ps1` scored 95.6% (65/68) prior to writing `docs/reviews/hardening-pass-reviews.md`, `llms-full.txt`, and creating the initial commit on `main`. | Added `docs/reviews/hardening-pass-reviews.md`, generated `llms-full.txt`, and committed cleanly on `main` with real identity. |

## Cycle 2 — Cross-Artifact Numerical Consistency, Schema & Clean-Room Verification (2026-12-06)
Scope: Cross-file number verification (`README.md`, `CLAIMS.md`, `paper/main.tex`, `outreach/`, `data/`), strict `repo-standard.schema.json` validation, zero-leak security check, and `Audit-Repo.ps1` re-score.

| ID | Class | Target | Finding | Resolution |
|---|---|---|---|---|
| H2-01 | `concern` | Public files vs. `PRIVATE_SECURITY_ADVISORY/` | Verified zero S1/S2 exploit payloads or disclosure gadgets anywhere in public tracked files and confirmed `.gitignore` blocks `PRIVATE_SECURITY_ADVISORY/`. | Confirmed 0 leaks; `git check-ignore -v` verified `.gitignore:5` matches strictly. |
| H2-02 | `blindspot` | `pytest` root directory discovery | Before adding repository-local `pyproject.toml`, `pytest` walked upward to the parent folder's `pyproject.toml`. | Added self-contained `pyproject.toml` with `[tool.pytest.ini_options]`, anchoring `pytest` strictly inside `lts-errata-collapse-suite/`. |
| H2-03 | `issue` | `dist/Donahue_2026_lts_errata_collapse.pdf` & `dist/arxiv_submission.tar.gz` | Verified all counts, SHA-256 prefixes, theorem names, and oracle metrics in the PDF match `data/` and `results/` verbatim; verified clean-room compilation of `arxiv_submission.tar.gz`. | 0 numerical discrepancies; clean-room Tectonic compilation succeeded with exit 0. |
| H2-04 | `problem` | External `gh` CLI authentication | Local `gh auth status` reports invalid keyring token + proxy TLS CA mismatch; creating/pushing a new remote GitHub repository or submitting live GitHub issues requires interactive user authentication. | Documented transparently; prepared full local Git repo on `main`, offline `git bundle` instructions (`docs/operations.md`), and human-reviewable `outreach/` drafts. |
| H2-05 | `bug` | `scripts/extract_lts_evidence.py`, `scripts/run_mutation_check.py` | Cycle 2 Python 3.9 re-run caught `Path.write_text(..., newline="\n")` (Python 3.10+ only) and 2 remaining CRLF JSON files (`errata_e1_e7_manifest.json`, `e7_wiki_contamination.json`). | Replaced with Python 3.9-compatible `Path.write_bytes(...encode("utf-8"))` (strict LF on all OSes), normalized `scripts/Audit-Repo.ps1` to LF, and regenerated `data/MANIFEST.sha256` & `CHECKSUMS.sha256` (0 CRLF files repository-wide). |

## Cycle 3 — Fresh End-to-End Clean Verification & Final Gate Sweep (2026-12-06)
Scope: Fresh execution of all 6 Lean 4.35.0 kernels, all 5 differential oracles, mutation testing, `pytest`, `check_readme_axioms.py`, `CHECKSUMS.sha256` generation, and final `Audit-Repo.ps1` check after commit on `main`.

| ID | Class | Target | Finding | Resolution |
|---|---|---|---|---|
| H3-01 | `conflict` | None remaining | Verified zero remaining rule conflicts between Build Standard v1.2.0 (`R1`--`R8`), Playbook v1.3, and `SECURITY.md`. | All applicable Build Standard items at **100.0% (68/68)**, Core **100.0% (30/30)**, 0 errors, 0 partial, 0 unknown. |
| H3-02 | `dilemma` | Windows `bwrap` availability | Local Windows `lake comparator --paranoid` lacks Linux `bwrap` sandboxing while Linux CI runs with full `bwrap`. | Documented transparently in `LIMITATIONS.md`, `REPLICATION.md`, and `paper/main.tex` Section 6(4); both local Windows 6-kernel run and Linux CI sandboxed workflow provided. |
