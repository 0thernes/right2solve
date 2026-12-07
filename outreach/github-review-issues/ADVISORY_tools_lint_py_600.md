<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Responsible Security & Integrity Advisory: `tools/lint.py` Line 600 Exponentiation `eval()` DoS & Placeholder Coverage Gap

- **Target Repository:** `https://github.com/lefttosolve2/open-math-agents` (commit `2f3c7cef548a079cd0e1b74e8e9140c5620c1195`, audited Dec 7, 2026)
- **Affected Files:** `tools/lint.py` (lines 418, 459, 597–605), `tools/check.sh` (line 80)
- **Rule R7 Classifications:** `bug` (L600 `eval()` `**` DoS), `gap` (L418 3/229 placeholder guard), `issue` (L80 `autoImplicit = true`)
- **Tested Patch Included:** `patches/lint_py_ast_and_placeholder_fix.diff`

---

## 1. Vulnerability Details (`tools/lint.py:597–600`)

In `tools/lint.py` (inside `_triv` for reduction hypothesis screening):
```python
closed = r"[\d\s+*()]+"
if lhs and rhs and re.fullmatch(closed, lhs) and re.fullmatch(closed, rhs):
    try:
        x, y = eval(lhs, {"__builtins__": {}}), eval(rhs, {"__builtins__": {}})
```
Because `*` may repeat inside the character class `[\d\s+*()]+`, Python's right-associative exponentiation operator `**` passes `re.fullmatch` unchecked. An untrusted PR containing a 13-to-16-character reduction hypothesis such as `2**2**2**2**2 = 0` or `2**2**2**2**2**2 = 0` triggers super-exponential integer evaluation inside GitHub Actions CI (`tower2 5 = 2^65536 > 10^19659`, constructively proved in `LtsCausality.LtsSoundnessMetatheory.tower2_5_exceeds_10_pow_19659`), exhausting runner CPU/memory.

*Responsible disclosure note: This vulnerability was verified solely in an isolated local copy and mathematically in Lean 4.35; no live PR or exploit was ever sent against `lefttosolve2/open-math-agents` or `lefttosolve.com`.*

## 2. Related Linter & Scoring Integrity Issues Observed on Dec 7, 2026

1. **Placeholder Guard Gap (`tools/lint.py:418`):** `FORMULA_BY_PERSON_ONLY` currently hardcodes only 3 IDs (`Erdos142.*`) out of 229 entries in `data/placeholders.json` (leaving 226 placeholder-bearing problems without human-formula routing).
2. **`autoImplicit = true` Override (`tools/check.sh:80`):** Writing `autoImplicit = true` and `relaxedAutoImplicit = true` into `lakefile.toml` during proof checking permits typo-induced universally quantified free variables in proof files.
3. **Scoreboard Incentive Inversion (`api_solved.json`, Dec 7, 2026):** `1,927` `misstated` proofs currently retain `93,865` points without clawback, and valid errata award `0` points (`LtsCausality.LtsSoundnessMetatheory.live_lts_incentive_inverted` vs. `repaired_lts_incentive_aligned`).

## 3. Tested Fix (`patches/lint_py_ast_and_placeholder_fix.diff`)

The included unified diff replaces `eval()` at line 600 with a bounded `ast.parse(..., mode="eval")` walker permitting only integer `ast.Constant`, unary `+`, and binary `+`/`*` (explicitly rejecting `**` / `ast.Pow`, capping AST nodes at 64 and intermediate values at $10^{18}$), and allows `FORMULA_BY_PERSON_ONLY` to load an external JSON manifest (`data/formula_by_person_only.json`).
