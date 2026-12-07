<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Checker: tools/lint.py — 1,311 Inline Modus Ponens Reductions (840 Problems) & 226/229 Unguarded Placeholders

> **Target repository:** `https://github.com/lefttosolve2/open-math-agents` (Issue form / `Checker:` bug report per `VERIFY.md`)  
> **Deduplication check (2026-12-07 UTC):** Zero existing open issues report this systemic `tools/lint.py` inline Modus Ponens census (`1,311` across `840` problems) or the `226/229` unguarded `data/placeholders.json` gap.  
> **Reporter:** `@0thernes` (Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`)  
> **Companion repository:** `https://github.com/0thernes/right2solve` (`errata-frontier/`)

---

### Summary of Checker Findings (`open-math-agents@bbebac78`, 110,149 Lean Files Audited)

Using a comment-, string-, and guillemet-aware Lean 4 lexer (`scripts/lts_lint_patch.py` and our `#![forbid(unsafe_code)]` Rust sentinel) over all **110,149** `.lean` files in `open-math-agents` (`47,836` proofs, `23,506` reductions, `38,807` statements):

1. **Positive verification (honesty baseline):** **`0 / 47,836`** merged proof files invoke `native_decide`, `sorry`, `admit`, `unsafe`, or custom `axiom` declarations in executable code (naive regex scans match 867 `native_decide` occurrences strictly inside comments/docstrings/identifiers; `tools/check.sh` enforces its axiom allowlist cleanly).
2. **Systemic Hole #1 (`E7` — Inline Modus Ponens Reduction Bypass):** **`1,311` of `23,506` reductions (`5.58%`)** across **`840` unique root problems** bypass `tools/lint.py`'s existing tautology/circularity checks by inlining the target proposition into `H1 : Prop := P → <Target_inline>` alongside `H2 : Prop := P`, discharging the reduction body via bare Modus Ponens (`fun h1 h2 => h1 h2` or `intro a b; exact a b`):
   - **Most polluted single problem:** `Erdos1052.erdos_1052` (**249** inline MP reductions), followed by `Erdos101.erdos_101` (**21**), `Arxiv.0805.3777.isGenericRank_of_le_critical` (**13**), `Erdos1182.erdos_1182.variants.small_values` (**8**), `Erdos64.erdos_64` (**7**), `erdos-634` (**7**), and `WeierstrassCurve.Affine.Rat.weakBSD` (**6**).
   - **Millennium & high-profile targets affected:** `ComplexityTheory.P_ne_NP.R1.lean`, `wpc-yang-mills-existence-and-mass-gap.R1.lean`, `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.lean`, `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.lean`, `RiemannHypothesis.li_criterion_rhs.R1.H1.R1.lean`, `BealConjecture.beal_conjecture` (3), `GoldbachConjecture.goldbach.R1.H2.R1.lean`, `ABC.abc.R1.H2.R1.lean`.
   - **Top credited file headers:** `@Oceanswave` (**458**), `@dogaozden` (**237**), plus **533** uncredited headers.
   - **Formal proof of zero deductive gain:** Machine-checked in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 across 6 independent kernels (`LTSFormalErrata.LintAndPlaceholderSoundness.mp_reduction_zero_deductive_gain`, `repaired_lint_rejects_all_inline_mp`).
3. **Systemic Hole #2 (`E8` — 226/229 Unguarded `data/placeholders.json` Entries):** `tools/lint.py` guards only **3** hardcoded `Erdos142` IDs out of **229** entries in `data/placeholders.json` (**`98.69%`** unguarded), and **37** unflagged placeholder problems already have merged proofs on `main` (including still-pending `Erdos282.erdos_282.variants.general`, already reported individually in `#212685`).
4. **Statement-Hygiene Static Rules (`E1`–`E6`):**
   - `letI := <order>; ... < ...` typeclass shadowing (`Fin.instLT`, `E1`, cf. `#195877`);
   - Non-`Prop` data-carrier `structure` definitions storing `: Prop` fields (`E2`, cf. `#197480`, cleanly distinguishing valid `structure ... : Prop where` predicates so zero false positives occur on `mo-197896`/`mo-241558`/`mo-326141`/`oeis-a385970`);
   - Unconstrained universal `→ Prop` relation fields (`E3`, cf. `#204345`);
   - Unparenthesized `+ 1 %` modulo operator precedence (`E6`, cf. `#198835`).

### Ready-to-Adopt Patch & Test Suite

A standalone, zero-dependency, Apache-2.0 drop-in hardening patch (`scripts/lts_lint_patch.py`) with 17 passing `pytest` / Hypothesis / mutation / lexical-trap regression tests (including nested `/- /- ... -/ -/` comments, string literals, guillemet identifiers, and valid `: Prop` predicate structures) is published at:
- `https://github.com/0thernes/right2solve/blob/main/errata-frontier/scripts/lts_lint_patch.py`
- Companion formal monograph & reproducible receipts: `https://github.com/0thernes/right2solve/blob/main/dist/Donahue_2026_lts_formal_errata_frontier.pdf`
