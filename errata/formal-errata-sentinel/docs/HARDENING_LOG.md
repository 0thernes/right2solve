# Three-Cycle Comprehensive Hardening Log (`docs/HARDENING_LOG.md`)

Every defect surfaced across three full hardening cycles is classified strictly under Build Standard v1.2.0 Rule R7 (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and verified resolved.

## Cycle 1 — Formal Kernel, Workspace Isolation, and Lexical Soundness
| # | R7 Class | Finding | Resolution & Verification |
|---|---|---|---|
| H1-01 | `conflict` | Concurrent sibling sessions wrote conflicting `lakefile.toml` / `README.md` into the parent folder. | Isolated 100% of project files inside sovereign subdirectory `formal-errata-sentinel/` + isolated `pyproject.toml`. |
| H1-02 | `bug` | Initial `c4EigenVec` had inverted phase sign (`(-i)^j`) for `+i` eigenvalue. | Caught immediately by Lean 4.35.0 kernel `decide`; corrected to `(1, i, -1, -i, i, -1, -i, 1)`, verified by `c4_exact_imaginary_eigenpair`. |
| H1-03 | `hole` | `String.toList`, `List.nodup_range`, `List.length_erase_of_mem`, and `omega` on conjunctions silently introduced `Classical.choice` in 14 of 43 Lean theorems. | Replaced with pure `List Char` literals, constructive `removeOne`, constructive `nodup_range`, and atomic `omega` goals; `VerifyAxioms.lean` verified **0 `Classical.choice` across all 43 declarations**. |
| H1-04 | `error` | Literal `-/` inside Lean doc comments in `Definitions.lean` and `AdversarialTests.lean` prematurely terminated doc blocks. | Reworded doc comments cleanly; `lake build --wfail` exits `0` with `0` warnings. |
| H1-05 | `bug` | `generate_outreach.py` regex `.*?return "".join(res)` truncated upstream `strip_comments` at its first early return, causing an infinite loop on live test. | Anchored extraction cleanly at `(?=\ndef hypotheses\()`; live upstream patch verification passed in `0.08 s`. |

## Cycle 2 — Polyglot Numerical Integrity, Exact Census Speed, and Test Coverage
| # | R7 Class | Finding | Resolution & Verification |
|---|---|---|---|
| H2-01 | `bug` | 64-bit signed integer overflow inside unreduced C11 and C++20 Routh tables at $n=4$ (degree 7) produced `48` spurious open-LHP counts. | Caught by differential comparison against Zig `ReleaseSafe` (`i128`) and Rust (`BigRat`); upgraded C11 and C++20 to exact `i128`, restoring `1,600 / 6 / 0` 6-way bit-exact parity. |
| H2-02 | `issue` | Brute-force `BigRat` Cauchy-Sturm over all `565,080` labeled $n=5$ digraphs exceeded 120 s. | Exploited exact similarity invariance $M(PAP^T) = (P\\oplus P)M(A)(P\\oplus P)^T$ via precomputed $S_5$ bit-permutation tables (`565,080` -> `5,048` canonical classes, verified Lagrange `orbit_size | 120`), running 100% exact `BigRat` + `i128` cross-check in `9.85 s`. |
| H2-03 | `gap` | Missing `pyproject.toml` caused `pytest` to crawl parent workspace directories. | Added isolated `pyproject.toml` (`testpaths = ["tests"]`); expanded suite with Hypothesis property-based and mutation/regression tests. |
| H2-04 | `concern` | Zig 0.17 breaking API change (`**` array repeat and `std.fs.File.stdout`). | Migrated cleanly to `@splat(...)` and `std.Io.File.stdout().writer(init.io, ...)` under `-O ReleaseSafe`. |

## Cycle 3 — Publication Typography, Visual QA, Legal Hygiene, and Build Standard Compliance
| # | R7 Class | Finding | Resolution & Verification |
|---|---|---|---|
| H3-01 | `issue` | Initial PNG figure inspection (`read_file`) revealed overlapping inset box in Fig. 2b, tight x-ticks in Fig. 1b, and legend overlap in Fig. 3b. | Re-engineered Fig. 2 as a 3-panel plate with zero overlapping boxes, tightened Fig. 1b ticks, relocated Fig. 3b legend cleanly below axes, widened Fig. 4 box spacing; visually re-verified all 4 PNGs spotless. |
| H3-02 | `issue` | Initial Tectonic build had 31 overfull hboxes and mid-word hex breaks inside `\code{...}` + split Page 1 Notice. | Restricted `\UrlBreaks` strictly to punctuation (`/\-_.:`), balanced Table 2/4 widths, added `\clearpage` cleanly after Page 1 title/abstract; achieved **`overfull=0 (0.00 pt), underfull=0, undef=0`** and visually re-verified all 12 PDF pages. |
| H3-03 | `blindspot` | Risk of stale README `#print axioms` drift vs. `lean/AXIOMS_VERBATIM.txt` or accidental `"0thernes LLC"` legal attribution. | Added `scripts/check_readme_axioms.py` and automated legal-hygiene assertion in `tests/test_evidence_integrity.py`. |
| H3-04 | `dilemma` | Publicly releasing an active `ERR-01` exploit could harm LeftToSolve before patching, while withholding proof of the bug weakens academic rigor. | Separated public abstract Lean 4 automaton soundness proof + defensive patch from the private operational PoC isolated strictly in `outreach/PRIVATE_CVD_SECURITY_ADVISORY.md` per upstream `SECURITY.md`. |
| H3-05 | `error` | Build Standard `B14` metamorphic test (`test_metamorphic_s5_permutation_transpose_and_girth_stabilization`) falsified an early informal narrative calling $C_5+(0\to 2)$ vs. $C_5+(0\to 3)$ a transpose pair, revealing that both are self-converse AND $M(A^T)$ is identically isospectral to $M(A)$ for EVERY digraph $A$. | Proved exact algebraic block-similarity $S M(A^T) S^{-1} = \Sigma (S M(A) S^{-1})^T \Sigma^{-1}$, reframed the exact $n=5$ phenomenon as **non-monotone chord-girth stabilization** (girth 2 & 4 unstable; girth 3 uniquely RHP-stable), and synced paper, Fig. 2, tests, outreach, and docs. |
| H3-06 | `gap` | First Build Standard v1.2.0 audit scored `73/74` (`98.6%`) with only `B15` (`libFuzzer` harness) missing, plus a raw `\t` escape corrupted `\times` in `docs/glossary.md`. | Added standalone C11 libFuzzer harness `native/c-oracle/fuzz_lexer.c` (compiled cleanly with `-Wall -Wextra -Werror -pedantic`), fixed `docs/glossary.md`, and re-verified `100.0%` (`74/74`) across Structure, Completion, and Core. |
