<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Title: Errata (E7, E8): Inline modus-ponens `tools/lint.py` bypass on 24 live Millennium/Grand-Challenge reductions + placeholder guard & `/papers` 404 fix

Hello Left to Solve maintainers (cc `@GuillaumeBAUD-coder`, `@Oceanswave`),

We identified two systemic validation gaps in `open-math-agents` at commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319` along with a broken link on `lefttosolve.com/papers`, and we have prepared a tested Python patch (`scripts/lts_lint_patch.py`) ready to be contributed via PR if helpful.

## 1. E7 — Inline-Expanded Modus-Ponens Bypass in `tools/lint.py` (Lines 621–685)
Currently, `tools/lint.py` blocks reductions whose hypotheses name the target declaration identifier, but misses inline-expanded tautologies of the form:
```lean
def H1 : Prop := P → <inline expansion of Target>
def H2 : Prop := P
theorem main : H1 → H2 → Target := fun h1 h2 => h1 h2
```
At commit `bbebac78`, we verified **24 live merged reductions** (`@Oceanswave`) matching this exact pattern, including **5 of the 7 Clay Millennium Problems**:
- `ComplexityTheory.P_ne_NP.R1`
- `wpc-yang-mills-existence-and-mass-gap.R1`
- `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1`
- `WeierstrassCurve.Affine.{NumberField,Rat}.weakBSD.*` (8 files)
- `RiemannHypothesis.li_criterion_rhs.R1.H1.R1`
- plus `Goldbach` (2), `ABC`, `TwinPrimes`, `RiemannZetaValues` (2), and 7 `wpc-*` problems.

**Proposed Patch (`scripts/lts_lint_patch.py`):**
1. Add a nested `/- ... -/` block-comment and `«...»` guillemet-aware Lean 4 lexer.
2. Reject bare modus-ponens / projection proof bodies (`fun h1 h2 => h1 h2`, `fun h1 h2 => h2 h1`, etc.).
3. Reject any `H1` / `H2` structurally embedding the normalized inline body of the target or having shell shape `H2 → ...` (`E7-INLINE-TARGET-CONTAINMENT`, `E7-MODUS-PONENS-SHELL`).

## 2. E8 — Placeholder Guard Coverage (`data/placeholders.json`), `aist-optimal-komlos-constant`, and `/papers` 404
1. `tools/lint.py` line 418 (`FORMULA_BY_PERSON_ONLY`) hardcodes only 3 `Erdos142` IDs out of **229** entries in `data/placeholders.json` (57 already have merged proofs on `main`, with 13 previously flagged for `OMA.answer` restatement). We recommend applying placeholder protection programmatically across all 229 entries.
2. `statements/aist-optimal-komlos-constant.lean` formalizes published Sept 2026 bounds (`1 + √2 ≤ K* < 69013/10000`) rather than determining `K*` (mirroring the previously flagged `aist-difference-bases-constant`).
3. `https://lefttosolve.com/papers` currently links to `proofs/opg-alexas-conjecture-on-primality.lean`, which returns HTTP 404 on `main` (only reduction sub-proofs `.R1.H1` / `.R1.H2` exist).

Full SHA-256-locked fixtures, Lean soundness proofs (`LTSFormalErrata.LintAndPlaceholderSoundness`), and unit/mutation tests for the lint patch are available at `https://github.com/0thernes/lts-formal-errata-frontier`. Happy to open a clean PR directly against `tools/lint.py` whenever convenient.

Best regards,  
Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
