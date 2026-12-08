<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# LTS Formal Errata Frontier (`lts-formal-errata-frontier`)

Commit-pinned forensic errata audit (`E1`–`E9`) of Left to Solve (`lefttosolve.com`, `wiki.lefttosolve.com@bbb65165`, `lefttosolve2/open-math-agents@bbebac78`) paired with a seven-link, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 constructive repair suite verified across six independent Lean kernels and six compiled/executed polyglot engines.

![Status](https://img.shields.io/badge/status-active-brightgreen.svg)
![Version](https://img.shields.io/badge/version-1.0.0-blue.svg)
![Lean](https://img.shields.io/badge/Lean-4.35.0_(6_kernels)-purple.svg)
![Axioms](https://img.shields.io/badge/Classical.choice-0_(zero)-success.svg)
![License](https://img.shields.io/badge/license-Apache--2.0_%2F_CC--BY--4.0-informational.svg)

**Maintenance status:** active (`status: active`) — independent research artifact; issues and replication reports welcome.

> **Epistemic Status:** Independent research preprint by **Alexander Stephen Donahue** (ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA); **not peer reviewed**. Resolves `0 / 1,900` open grand conjectures in Left to Solve — every formal repair proves an explicitly scoped mathematical theorem (detailed in [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) and [`LIMITATIONS.md`](LIMITATIONS.md)).

![Errata Taxonomy and Corpus Scale](paper/figures/fig1_errata_taxonomy.png)

## Quickstart

All formal proofs, polyglot verifiers, quantum cross-checks, and test suites run **100% offline** from a clean clone:

```bash
# 1. Verify all 64 Lean 4.35.0 theorems across all 6 independent kernels + tamper test
python scripts/verify_lean_six_kernels.py

# 2. Build & run all 6 polyglot engines (Rust, Zig, C11+x86-64 ASM, C++20, Eshkol, Python) + lint patch
python scripts/collect_polyglot_receipts.py

# 3. Run live Tsotchke Moonlab WASM, QGTL differential geometry, & 64-batch QRNG control
python scripts/run_quantum_stack.py

# 4. Run pytest (receipts, Hypothesis property tests, negative tests, mutation tests)
python -m pytest -v tests/test_all.py
```

Or run `just reproduce` (see [`justfile`](justfile)).

## Usage Examples

- **Standalone quickstart demo:** `python examples/quickstart_verify.py`
- **Run our upstream hardening patch against all 20 pinned LTS fixtures:** `python scripts/lts_lint_patch.py`
- **Run the Safe Rust (`#![forbid(unsafe_code)]`) Lean 4 lexer/scanner directly:**
  `cargo run --release --manifest-path rust/Cargo.toml -- data/lts_evidence/fixtures`
- **Dry-run the collegial academic outreach dispatcher:** `pwsh -File outreach/dispatch_gh_issues.ps1`

## Summary of Audited Errata (`E1`–`E9`) & Linked Repairs

| ID | R7 Class | Audited LTS Target (`open-math-agents@bbebac78`) | Constructive Lean 4.35.0 Repair (`PalomarSolution.lean`) |
| :--- | :--- | :--- | :--- |
| `E1` | `bug` | `opg-order-invariant-queries` (`Fin.instLT` shadowing) | `Palomar.main_e1_order_invariant_collapse_tw0` (constructive EF game + `elimOrder`) |
| `E2` | `hole` | `wpc-hilbert-twelfth-problem` (`Prop` data fields, 229B solve) | `Palomar.main_e2_e3_polarity_duality_and_cyclotomic` (polarity duality + $\mathbb{Z}[x]$ cyclotomics) |
| `E3` | `hole` | `wpc-final-state-conjecture` (unconstrained `evolvesTo`, 311B) | `Palomar.main_e2_e3_polarity_duality_and_cyclotomic` (`GuardedSpec`, `UnitaryEvolutionModel`) |
| `E4` | `bug` | `wp-manin-conjecture` (`n = 1` singleton degeneracy) | `Palomar.main_e4_manin_repair_and_bounds` ($\mathbb{P}^1 \subset \mathbb{P}^2$ exact totient + linear bounds) |
| `E5` | `gap` | `wp-bost-conjecture` (indiscrete `TwoPt` non-$T_0$) | `Palomar.main_e5_bost_topology_repair` (finite $T_1 \Rightarrow$ discrete $\Rightarrow$ connected $\le 1$) |
| `E6` | `bug` | `wp-...-holyhedron` (`j + 1 % n` precedence vacuity) | `Palomar.main_e6_holyhedron_repair` (vacuity proof + 2D punctured-square witness) |
| `E7` | `hole` | `tools/lint.py` + 24 live `@Oceanswave` MP reductions (5/7 Clay Millennium) | `Palomar.main_e7_e8_lint_and_placeholder_soundness` + `scripts/lts_lint_patch.py` |
| `E8` | `error` | `data/placeholders.json` (226/229 unguarded), Komlós, `/papers` 404 | `Palomar.main_e7_e8_lint_and_placeholder_soundness` (`GuardedPlaceholder`) |
| `E9` | `error` | `KoaOkano` 8 unflagged OEIS proofs; `/physics` empty | `Palomar.main_e9_quantum_sic_and_purity` ($d=2,3$ SIC-POVMs + purity floor + Moonlab/QGTL) |
| `L8` | `hole` | Whole-corpus `lib/auditstatic.ts` hazards (`nat_sub`, `nat_div`, `→/↔`, `sSup ∅`) | `Palomar.main_link8_syntax_hazards` (constructive truncation, div-0, 8-row `→/↔`, nonempty sup) |
| `L9` | `gap` | Generalizing `mo-387042` (`x^y y^z = z^x`), `mse-2359790`, Zelinsky | `Palomar.main_link9_diophantine_frontier` (infinite Sun family $\forall b \ge 1$ + primorial/Zelinsky) |

## Verbatim Six-Kernel Axiom Audit (`results/lean_axioms.txt`)

All 91 exported theorems pass **zero Mathlib** and **zero `Classical.choice`** across `lean 4.35.0`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin` (`permitted_axioms = ["propext", "Quot.sound"]`), `con-leche --verified`, and `con-ron --verified`. Verbatim flagship output checked by `scripts/check_readme_axioms.py`:

```text
'Palomar.main_e1_order_invariant_collapse_tw0' depends on axioms: [propext, Quot.sound]
'Palomar.main_e2_e3_polarity_duality_and_cyclotomic' depends on axioms: [propext, Quot.sound]
'Palomar.main_e4_manin_repair_and_bounds' depends on axioms: [propext, Quot.sound]
'Palomar.main_e5_bost_topology_repair' depends on axioms: [propext, Quot.sound]
'Palomar.main_e6_holyhedron_repair' depends on axioms: [propext, Quot.sound]
'Palomar.main_e7_e8_lint_and_placeholder_soundness' depends on axioms: [propext]
'Palomar.main_e9_quantum_sic_and_purity' depends on axioms: [propext, Quot.sound]
'Palomar.main_link8_syntax_hazards' depends on axioms: [propext]
'Palomar.main_link9_diophantine_frontier' depends on axioms: [propext, Quot.sound]
```

## Monograph & Verification Links

- **Frozen Monograph PDF:** [`dist/Donahue_2026_lts_formal_errata_frontier.pdf`](dist/Donahue_2026_lts_formal_errata_frontier.pdf) (11 pages, AMS-LaTeX, 0 warnings, 0.00 pt overfull hboxes)
- **Claims & Falsifiability:** [`CLAIMS.md`](CLAIMS.md) · [`FALSIFIABILITY.md`](FALSIFIABILITY.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`REPLICATION.md`](REPLICATION.md)
- **Collegial Outreach Pack:** [`outreach/README.md`](outreach/README.md)
- **License:** Dual-licensed — original source code under [`Apache-2.0`](LICENSE); original monograph, PDFs, datasets, outreach drafts, and documentation under [`CC-BY-4.0`](LICENSE-DOCS).
