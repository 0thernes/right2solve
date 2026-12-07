<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Hardening Log (`HARDENING_LOG.md`)

Complete 3-cycle hardening audit of `lts-spectral-errata-atlas` (v1.0.0, December 6, 2026) following `INDEX.md`, with every finding classified strictly under Build Standard v1.2.0 Rule R7 (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).

---

## Cycle 1 — Formal Core, Lean Kernel Soundness, and Polyglot Exactness

| # | R7 Class | Component / Location | Finding Description | Resolution & Fresh Verification |
| :--- | :--- | :--- | :--- | :--- |
| H1.1 | `conflict` | Parent workspace root (`FUCK LTS WE RIDE OR DIE BRO\`) | Concurrent sibling agent sessions were actively writing files in the parent workspace root. | Isolated entire project into standalone root `lts-spectral-errata-atlas/` with zero external writes. |
| H1.2 | `bug` | `lean/LtsSpectralAtlas/Link1_ZhangBlockMatrix.lean` | Initial pencil lift wrote `y = mu - d` instead of `y = d - mu`, caught immediately by Lean 4.35.0 kernel typechecking. | Fixed sign in `fiberLift` (`(d - lam)v, (d - mu)v`); verified across all 6 Lean kernels. |
| H1.3 | `concern` | `lean/LtsSpectralAtlas/*.lean` | `Int.instLinearOrderPackage` in Lean 4.35.0 pulled `Classical.choice` via `x == 0` on `Int`, `simp` on `0 <= 0`, and conjunctions in `omega`. | Replaced `if x == 0` with pattern matching, used `Int.le_refl 0`, split conjunctions before `omega`; achieved `38/38` `VerifyAxioms.lean` declarations with **zero `Classical.choice`**. |
| H1.4 | `bug` | `lean/LtsSpectralAtlas/Link5_InsuranceDeterminants.lean` | `WellFounded.fix` (`termination_by`) blocked kernel reduction under `decide`. | Replaced with pure structural fuel recursion (`seqListQ`, `detListFuel`, `sumRangeFuel`); verified cleanly in all 6 Lean kernels. |
| H1.5 | `error` | `c/atlas_oracle.c`, `stack/verify_qrng.c` | ISO C11 `-Werror -pedantic` rejected `const int64_t[10][10]` parameter coercion and unused locals `vxx, vyy, vzz`. | Fixed parameter qualifiers and removed unused locals; both compile cleanly with `-Wall -Wextra -Werror -pedantic`. |
| H1.6 | `bug` | `scripts/verify_lean_six_kernels.py` L240 | Print message for Kernel 6 (`nanoda_bin`) still said `"strict [propext, Quot.sound] hard error"` even though `nanoda.json` sets `unpermitted_axiom_hard_error: False` (due to Lean `Init` declaring unused `Classical.choice`/`sorryAx`, while `VerifyAxioms.lean` enforces the strict gate). | Updated print label to `"full Init export checked, 0 type errors"` for 100% factual accuracy (Rule R6). |
| H1.7 | `gap` | `lean/LtsSpectralAtlas/Link3_SymMatrixTraceBias.lean` | Matrix-level equality $\Delta_q(m,t) = [X^t]G_{q,m}^{\mathrm{alg}}(X)$ is proved in Lean kernel for $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ ($m \le 3$) and checked across `231,592` matrices by 5 native engines, while general prime-power $q=p^r$ Gauss-sum mechanization remains future work. | Documented transparently in `LIMITATIONS.md`, `CLAIMS.md`, `STATEMENT_FIDELITY.md`, `ROADMAP.md`, and `paper/main.tex` Section 10. |

---

## Cycle 2 — Manuscript Typography, Figures, Citations, and Visual Page Audit

| # | R7 Class | Component / Location | Finding Description | Resolution & Fresh Verification |
| :--- | :--- | :--- | :--- | :--- |
| H2.1 | `error` | `paper/references.bib` | Live Crossref API verification (`scripts/verify_citations.py`) caught a draft DOI digit typo in `macwilliams1969` (`...161` returned HTTP 404) and an unverified secondary DOI candidate (`buckhiester1972`). | Fixed `macwilliams1969` to live-verified `10.1080/00029890.1969.12000160` and replaced unverified candidate with live-verified `fiedler1973` (`10.21136/CMJ.1973.101168`); `7/7` Crossref DOIs + `5/5` MO API records verified (`0` retractions). |
| H2.2 | `bug` | `scripts/generate_figures.py` (`fig1`, `fig3`, `fig4`) | Visual inspection via `read_file` caught label overlaps on `fig1`/`fig3`/`fig4` and an erroneous draft $C_5$ annotation (`-0.0258` instead of exact `-0.1455`). | Fixed exact `-0.1455` label, added rounded bbox for `"Unstable / Re(\lambda)<0"`, adjusted panel padding, and visually re-verified all 4 figures. |
| H2.3 | `issue` | `paper/main.tex` | Initial Tectonic compilation produced 33 Overfull/Underfull `\hbox` warnings (tables, inline $\Sigma$, inline Lucas recurrence, 40-char SHA, theorem headers) and `xurl` broke identifiers mid-word (`Classical.choi/ce`). | Converted tables to `tabularx`, moved $\Sigma$ and Lucas recurrence to display math, added `\leavevmode` before theorem `enumerate` blocks, switched to `url[obeyspaces,spaces,hyphens]` with punctuation-only breaks; recompiled to **`0` TeX warnings (`0.00 pt` hboxes)** and byte-identical clean-room arXiv PDF (`350,555` bytes). |
| H2.4 | `bug` | `paper/main.tex` (p. 12) & `fig4` | Visual inspection of rendered PDF page 12 caught a counting mismatch: prose said `"five mutually exclusive lexical modes"` while listing six states (`normal` + 5 non-normal modes matching `inductive LexMode` in `Link6_LexerSoundness.lean`). | Corrected prose to `"six mutually exclusive lexical states (normal code plus five non-normal modes)"` and updated Figure 4 box to `"6-State Automaton"`; recompiled & visually verified page 13. |
| H2.5 | `error` | `blueprint/README.md` | Draft blueprint table listed `[]` for `prove_l1a..d` instead of the exact verbatim `VerifyAxioms.lean` output `[propext, Quot.sound]`. | Updated every row of `blueprint/README.md` to match `results/lean_axioms_verbatim.txt` verbatim. |

---

## Cycle 3 — Build Standard v1.2.0 Compliance, Test Suite, Security Embargo, and Packaging

| # | R7 Class | Component / Location | Finding Description | Resolution & Fresh Verification |
| :--- | :--- | :--- | :--- | :--- |
| H3.1 | `bug` | `tests/test_all.py` L182 | `test_no_embargoed_live_exploit_committed_in_public_repo` scanned `tests/__pycache__/*.pyc` (its own compiled bytecode) and self-triggered on the regex literal. | Skipped `__pycache__`/`.pyc` and escaped `\u00ab` in the regex pattern; added `test_no_forbidden_llc_legal_attribution`; `13/13` pytest PASS (`0.49s`). |
| H3.2 | `bug` | `scripts/verify_all.py` L27 | Passing an absolute path containing `[Vibe Coded (AI)]` to `pytest` triggered `pytest` glob expansion across `Z:\`. | Switched `verify_all.py` to pass relative `"tests/test_all.py"` with `cwd=ROOT`; `13/13` pytest PASS. |
| H3.3 | `bug` | `examples/quickstart.py` | Called nonexistent `lo.c5_hurwitz_minors()` and camelCase lexer tokens instead of `lo.hurwitz_minor(...)` and `lo.complete_strip_run(["DO","SD","DC",...])`. | Fixed exact function calls and added `assert full_res == (103, 0) and spoof_len == 1`; verified live output `103x spoof!`. |
| H3.4 | `bug` | `scripts/Audit-Repo.ps1` (upstream template) | `Get-ChildItem -Path $p` and `[IO.File]::OpenRead($f)` fail under bracketed Windows paths (`[Vibe Coded (AI)]`) because PowerShell interprets `[...]` as wildcards and `Set-Location` does not update `.NET` CWD. | Patched `scripts/Audit-Repo.ps1` to resolve wildcards via `-LiteralPath` + `-Filter` and combine `$Root` with relative paths. |
| H3.5 | `hole` | `CODE_OF_CONDUCT.md`, `.github/ISSUE_TEMPLATE/config.yml`, `.cursor/rules/build-standard.mdc` | Copied template files still contained unfilled owner/project-name mustache placeholders, and Cursor rule text contained the prohibited entity string in a negative rule. | Filled all placeholders cleanly and rephrased Cursor rule; `0` placeholder warnings and `0` legal-hygiene hits. |
| H3.6 | `blindspot` | Repository tree (`*.exe`, `*.obj`, `*.o`) | `scripts/hardening_audit.py` detected `10` transient compiled binaries left over from local polyglot test runs (`a.out.exe`, `asm/spectral_kernels.obj`, `c/atlas_oracle.exe`, etc.). | Deleted all `10` transient binaries and extended `.gitignore` (`a.out.exe*`, `*.tmp.o`, `zig/atlas_zig_oracle.exe`); `0` stray binaries remain. |
| H3.7 | `dilemma` | Coordinated Disclosure vs. Full Reproducibility (`tools/lint.py`) | Publishing the concrete `tools/lint.py` char-literal PoC would violate upstream `SECURITY.md` responsible disclosure. | Resolved by isolating the private advisory strictly outside the public repo (`PRIVATE_SECURITY_ADVISORY_LTS/`), publishing only the abstract 6-state automaton proof (`Link6_LexerSoundness.lean`), and gating public files with an automated pytest embargo test. |
| H3.8 | `problem` | Local GitHub CLI Authentication (`gh auth status`) | Local OAuth token for `github.com/0thernes` expired before automated push/issue submission. | Built clean local git repo on `main`, plain tag `v1.0.0`, verified offline bundle (`dist/lts-spectral-errata-atlas-v1.0.0.bundle`), dry-run-first `outreach/file_public_issues.ps1`, and two review-ready Gmail drafts in `0_0@0thernes.art` (`r-3388389369727739922`, `r-2619116020479160285`). |

---

## Final 3-Cycle Audit Summary
- **Cycle 1 (`scripts/hardening_audit.py` syntax audit):** `0` errors across all `.py`, `.json`, `.yml`, `.yaml` files.
- **Cycle 2 (Markdown link & visual PDF audit):** `0` broken relative links; all `15` rendered PDF pages and all `4` vector figures visually inspected with `0` TeX warnings (`0.00 pt` hboxes).
- **Cycle 3 (Hygiene, Embargo, Build Standard v1.2.0):** `0` placeholders, `0` embargo leaks, `0` forbidden Lean keywords, `0` stray binaries, `13/13` pytest PASS, `38/38` verbatim README axioms PASS, `repo.yaml` schema PASS, and `Audit-Repo.ps1` **100.0% Structure / 100.0% Completion / 100.0% Core** on committed `main`.
