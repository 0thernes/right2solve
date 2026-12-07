# `lts-epistemic-collapse-frontier` (v1.0.0)

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20zero--Mathlib-2b6cb0.svg)](lean/lean-toolchain)
[![6-Kernel Verified](https://img.shields.io/badge/6--Kernel%20Lean-PASS%20(0%20Classical.choice)-2f855a.svg)](data/verification/six_kernel_report.json)
[![9-Stack FNV-1a64](https://img.shields.io/badge/9--Stack%20Oracle-898c7cd80bcb3456-2c5282.svg)](results/polyglot_stack_report.json)
[![Build Standard v1.2.0](https://img.shields.io/badge/Build%20Standard-v1.2.0-4a5568.svg)](repo.yaml)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-6b46c1.svg)](LICENSE)
[![Status: Active](https://img.shields.io/badge/status-active%20preprint%20(not%20peer%20reviewed)-d69e2e.svg)](LIMITATIONS.md)

**Epistemic Collapse in Automated Mathematical Leaderboards: A Five-Link Zero-Mathlib, Zero-Choice Formal Errata, Refutation, and Constructive Resolution Suite**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`)
- **Audit Program:** `Right2Solve` (`https://Right2Solve.com`)
- **Pinned Upstream Snapshot:** `github.com/lefttosolve2/open-math-agents` commit `703e2bea58a9db0719815619f7453cbea350677a` (`2026-12-07T08:22:34Z`) & `wiki.lefttosolve.com` commit `5886597c3ec493562a608525c26f00d906f75936`
- **Status:** Active (`v1.0.0`, Preprint — **Not peer reviewed** · `0 / 2,000` grand open conjectures retired; explicit honest boundary in [LIMITATIONS.md](LIMITATIONS.md))
- **Dual License:** Code under `Apache-2.0` ([LICENSE](LICENSE) + [NOTICE](NOTICE)); manuscripts, figures, outreach, and datasets under `CC-BY-4.0` ([LICENSE-DOCS](LICENSE-DOCS))

![Social Preview](docs/media/social-preview.png)

---

## Executive Verification Summary (Every Number Executed on the Current Tree)

| Verification Layer | Scope & Exact Measured Result | Trust Role |
|---|---|---|
| **6 Independent Lean 4.35.0 Kernels** | `lake build --wfail` (`13.82s`), `leanchecker --fresh` (`117.72s`), `leanchecker-paranoid --fresh` (`228.38s`), `con-leche --verified` (`26.77s`, `59,111` decls), `con-ron --verified` (`28.48s`, `59,111` decls), `nanoda_bin` (`168.00s`, `60,584` decls) | **Formal Trust Base** |
| **Verbatim Axiom Audit** (`lean/AXIOMS_VERBATIM.txt`) | **38 / 38** audited theorems: **7 zero-axiom**, **0 `Classical.choice`**, **0 `sorryAx`**, strictly `⊆ [propext, Quot.sound]` | **Formal Trust Base** |
| **Palomar Parity & Live Tamper Gates** | `11/11` `Challenge`/`Solution` + `1/1` `PalomarChallenge`/`PalomarSolution` exact match; **3 / 3** live negative tamper tests rejected (`exit 1`) | **Formal Trust Base** |
| **9 Polyglot & Quantum Stacks** | Safe Rust (`#![forbid(unsafe_code)]`), Zig, ISO C11 + UBSan + **6/6 mutants killed**, C++20 `constexpr` (**4 `static_assert`s**), x86-64 ASM (`658,419` triples), Eshkol R7RS (S-expr verified), Moonlab WASM (`16`-dim Haar), QGTL C11 (`120` $\mathbb{CP}^{15}$ pairs, max err `0.0`), QRNG C11 (`100k` checks, bit-exact `first5` match). Unanimous 4-way FNV-1a64: **`898c7cd80bcb3456`** | **Outside Lean Trust Base** (Classical Differential Checks) |
| **AMS-LaTeX Monograph & arXiv Bundle** | [Donahue_2026_lts_epistemic_collapse_frontier.pdf](dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf) (`284,626` B): **0 undefined refs/citations**, **0.00 pt overfull hboxes**, clean-room verified [arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz) (`106,432` B) | **Publication Artifact** |

---

## Five-Link Zero-Overlap Formal Errata & Resolution Chain

1. **Link 1 (`lean/LtsEpistemic/Link1_IdentifiabilityObstruction.lean`, `ERR-01`, `arxiv-2609.27384`, 89 pts):**
   - Exposes the regularity-asymmetry loophole in `statements/arxiv-2609.27384.lean` (`regular` on LHS of `↔`, omitted on RHS), proves unconditional refutation (`lts_asymmetry_loophole_refutation`), proves universal upper-triangular discrete identifiability for **all `n : Nat`** (`triangular_edge_global_identifiability`), and proves regular-interior sharpness (`regular_interior_nonidentifiability_sharp`).
2. **Link 2 (`lean/LtsEpistemic/Link2_CoquandLombardiPrimeFree.lean`, `ERR-02`, `mo-172350`, 78 pts):**
   - Proves proof-irrelevance method erasure (`cl_prop_irrelevance_erases_method`), proves the **universal prime-free lower bound** `CLDimLT (PolyCRing R) (n + 1) → CLDimLT R n` for **every commutative ring `R` and all `n : Nat`** (`cl_poly_down_universal`), and proves **100% prime-free constructive `dim_CL(F[X]) = 1`** for **every discrete field `F`** (`cl_poly_field_exact_dim_one`, `f5_poly_exact_dim_one`) — with zero `Classical.choice` and zero prime ideals.
3. **Link 3 (`lean/LtsEpistemic/Link3_KomlosDiscrepancy.lean`, `ERR-03`, `aist-optimal-komlos-constant`, 98 pts):**
   - Audits the 98-pt goalpost substitution ($1+\sqrt{2} \le K^* < 6.9013$ published bounds while $K^*$ remains open), proves $K(1) = 1$ tightly (`komlos_dim1_exact_upper`, `komlos_dim1_tight`), and proves Kunisky's $2^d \times 2^d$ orthonormal Haar binary-tree lower bound `kunisky_haar_discrepancy_all_depths` **universally for all `d : Nat`** in exact ordered $\mathbb{Z}[\sqrt{2}]$ (zero floats, zero `Classical.choice`), plus `kunisky_beats_two_at_depth_four` ($K(16) \ge 1 + \frac{3}{4}\sqrt{2} > 2$, exhaustively verified across all `65,536` depth-4 signings).
4. **Link 4 (`lean/LtsEpistemic/Link4_HypergeometricPeakErratum.lean`, `ERR-04`, `arxiv-2207.09757`, 57 pts):**
   - Upgrades PR #207018's single-point counterexample to Vazquez–Zhang–Qi–Krstic's `lem-conv2` into a **100% universal refutation across all `(N, i)` with `2N + 1 < i`** (`lem_conv2_universal_refutation`) AND proves the **complete repaired strict-unimodality and unique-global-peak theorem** at `j_max = (i + 1 + N) / 2 = j* + 1` (`lem_conv2_repaired_unique_global_peak`), plus exact signed evaluation (`-594` vs `-924`).
5. **Link 5 (`lean/LtsEpistemic/Link5_GovernanceObstruction.lean`, `ERR-05`, `ERR-06`, `ERR-07`, live `703e2bea` tools):**
   - Proves single-objector veto deadlock in `tools/review_vote.py` (`lts_review_vote_single_objector_veto`), 60-day gate & trusted-reviewer bypass (`lts_60_day_gate_and_trusted_bypass`), repaired `3:1` supermajority + escrow conservation (`repaired_governance_soundness`), exact conservation of the `42,934`-row / `1,202,593`-point ledger (`88.36%` non-confirmed-open points; `1,018` unreviewed pending `arxiv-*` holding `61,227` pts; `64 / 116 = 55.17%` explicit known lemmas), and live char-literal desynchronization in `tools/lint.py` (`lexer_char_literal_desync_703e2bea`).

---

## Quickstart

Clone the repository and run the one-command end-to-end verification suite:

```bash
python examples/quickstart.py               # Print audited live invariants & receipt hashes
python scripts/verify_all.py                # Sync check + quickstart + pytest + Build Standard audit + checksums
```

Full clean-room reproduction from scratch (6 Lean kernels + 9 polyglot stacks + 300-DPI figures + AMS-LaTeX PDF + arXiv tarball):

```bash
just reproduce
```

## Usage Examples

Run individual verification layers independently:

```bash
# 1. Formal Verification: all 6 Lean 4.35.0 kernels + 38-theorem zero-choice axiom audit + 3 live tamper gates
python scripts/verify_lean_six_kernels.py

# 2. Polyglot & Quantum-Analog Oracles: Safe Rust, Zig, ISO C11+UBSan+6 mutants, C++20, x86-64 ASM, Eshkol, Moonlab, QGTL, QRNG
python scripts/run_polyglot_stack.py

# 3. Figures & AMS-LaTeX Monograph + Clean-Room arXiv Tarball
uv run --no-project --with matplotlib --with numpy python scripts/generate_figures.py
python scripts/build_paper.py

# 4. Falsifiable, Property-Based (Hypothesis), Patch (`git apply --check`), Fixture SHA-256 & Schema Suite
uv run --no-project --with pytest --with hypothesis --with jsonschema --with pyyaml pytest -v
```

---

## Key Documents & Outreach Packages
- **Monograph PDF:** [dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf](dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf)
- **Clean-Room arXiv Tarball:** [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz)
- **Architecture & Threat Model:** [docs/architecture.md](docs/architecture.md) · [docs/threat-model.md](docs/threat-model.md) · [docs/preregistration.md](docs/preregistration.md)
- **LTS & `Right2Solve` Setup Manual:** [docs/LTS_RIGHT2SOLVE_OPERATIONS_MANUAL.md](docs/LTS_RIGHT2SOLVE_OPERATIONS_MANUAL.md)
- **Tech-Debt Triage (`White Papers` & `Repo Checklist`):** [docs/TECH_DEBT_TRIAGE_WHITE_PAPERS_AND_CHECKLIST.md](docs/TECH_DEBT_TRIAGE_WHITE_PAPERS_AND_CHECKLIST.md)
- **Master Adversarial Prompt v3.0:** [docs/MASTER_ADVERSARIAL_PROMPT_V3_RIGHT2SOLVE.md](docs/MASTER_ADVERSARIAL_PROMPT_V3_RIGHT2SOLVE.md)
- **Retroactive 10-Thread Upgrade Prompt:** [docs/RETROACTIVE_10_THREAD_UPGRADE_PROMPT.md](docs/RETROACTIVE_10_THREAD_UPGRADE_PROMPT.md)
- **FAQ, Glossary & Operations:** [docs/faq.md](docs/faq.md) · [docs/glossary.md](docs/glossary.md) · [docs/operations.md](docs/operations.md) · [docs/run-log.md](docs/run-log.md)
- **Hardening Index & 3-Cycle Log:** [HARDENING_INDEX.md](HARDENING_INDEX.md) · [HARDENING_LOG.md](HARDENING_LOG.md)
- **Ready-to-File Review Reports (`7`):** [outreach/github_review_reports/](outreach/github_review_reports/)
- **Verified Upstream Patches (`3`):** [outreach/patches/](outreach/patches/)
- **Polite Author Letters (`3`):** [outreach/author_letters/](outreach/author_letters/)
- **`Right2Solve.com` Feed:** [data/right2solve_errata_feed.json](data/right2solve_errata_feed.json)
