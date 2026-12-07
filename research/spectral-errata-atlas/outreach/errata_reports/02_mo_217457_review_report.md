<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `mo-217457` — Golf overwrite replaced ~1,000-line reviewed proof with degenerate $X_2 \equiv X_3 \equiv 0$ witness

- **Problem or step id:** `mo-217457` (`https://lefttosolve.com/p/mo-217457`, MathOverflow #217457)
- **Finding:** `An accepted proof only exploits a loophole` / `The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)`
- **Pull request concerned:** `#28432` (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. **Review-to-`main` drift (`content/open_review.json` vs. `proofs/mo-217457.lean`):**
   - `content/open_review.json` records `mo-217457` as `confirmed`, citing an approximately 1,000-line non-degenerate random-variable construction.
   - On `main` at commit `c9fb3b6d`, `proofs/mo-217457.lean` is a 12-line degenerate witness setting $X_2 \equiv 0$ and $X_3 \equiv 0$ identically (yielding constant marginal zero-masses $b_0 = c_0 = 1$ and flat $D_0 = D_1 = 1$, failing strict monotonicity solely via degeneracy).
2. **Root Cause:**
   - The formal statement allows degenerate zero-valued claim variables ($b_0 = 1$ or $c_0 = 1$), and post-review proof golfing replaced the non-degenerate construction without invalidating `open_review.json`.

## Constructive Resolution

1. **Tighten statement hypotheses:** Require genuinely non-degenerate claim variables with marginal zero-masses strictly in $(0, 1)$ (i.e., $0 < a_0, b_0, c_0, s_0 < 1$).
2. **Strict non-degenerate dual refutation (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):**
   In `lts-spectral-errata-atlas` (`lean/LtsSpectralAtlas/Link5_InsuranceDeterminants.lean`), we formalize exact rational `QPair` arithmetic and prove:
   - Under the explicit 3-atom dependent joint law $P(0,0,0) = 1/2$, $P(1,1,1) = 1/3$, $P(1,0,0) = 1/6$, every marginal zero-mass lies strictly inside $(0,1)$ ($a_0 = 1/2$, $b_0 = 2/3$, $c_0 = 2/3$, $s_0 = 1/2$), yet
     $$(D_0, D_1, D_2, D_3) = (1, 9/4, 3, 7/3), \qquad (\tilde{D}_0, \tilde{D}_1, \tilde{D}_2) = (-2, -7/4, -4),$$
     strictly refuting **both** monotonicity conjuncts ($D_3 = 7/3 < 3 = D_2$ and $\tilde{D}_1 = -7/4 > -2 = \tilde{D}_0$).
   - By contrast, under the independent uniform law $\mathrm{Bern}(1/2)^3$, $(D_0..D_4) = (1, 4, 28, 196, 1372)$ and $(\tilde{D}_0..\tilde{D}_3) = (-3, -16, -112, -784)$ obey exact ratio-7 monotone growth, isolating statistical dependence as the exact structural mechanism driving the refutation.
