# Erratum & Non-Degenerate Period-3 Repair: `mo-217457`

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Problem ID:** `mo-217457` (`statements/mo-217457.lean`, `proofs/mo-217457.lean`)
- **Attribution / Context:** Credit `@connoranderson` (wiki credit), `@Cameron-Lyons`, `@Genbox`, `@7fff-zip`, `@ricnov`, `@tox5tox5`, PR #28432
- **Audit Taxonomy Class:** `bug` (post-review proof-golfing overwrite to degenerate `(X, 0, 0)` witness)

## Summary
At commit `9db35619ffed296f7d6feac02667428f597e31d8`, `proofs/mo-217457.lean` uses a degenerate claim distribution `(X, 0, 0)` where the second and third claims are identically zero (`b(0) = c(0) = 1`), departing from the genuinely joint three-claim insurance recurrence intended in MathOverflow 217457.

## Machine-Checked Non-Degenerate Repair
`lean-bridge/MO217457_NonDegenerateRepair.lean` (Lean 4.33.1 Mathlib) and `lean/LTSAudit/InsuranceRecurrenceDet.lean` (zero-Mathlib Lean 4.35.0) prove the exact refutation on the strictly non-degenerate symmetric joint PMF `P(0, 0, 0) = 1/4`, `P(1, 1, 1) = 3/4` (`a(0) = b(0) = c(0) = s(0) = 1/4 ∈ (0, 1)`), yielding exact period-3 integer determinant sequences:
- `D_1 = [1, 16, 10, 1, 16, 10, ...]` (`D_1(1) = 16 > 10 = D_1(2)`),
- `D_2 = [-7, -1, -16, -10, ...]` (`D_2(0) = -7 < -1 = D_2(1)`),
simultaneously refuting both monotonicity conjectures infinitely often.
