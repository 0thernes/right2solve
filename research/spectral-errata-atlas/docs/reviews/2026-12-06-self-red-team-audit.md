<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Self Red-Team & Adversarial Review (`docs/reviews/2026-12-06-self-red-team-audit.md`)

- **Date:** 2026-12-06
- **Scope:** Full adversarial audit of `lts-spectral-errata-atlas` v1.0.0 prior to release freeze.
- **Status:** Internal red-team review completed (**Not external peer review**).

## Adversarial Attack Checklist & Dispositions

1. **Attack: Can any Lean theorem hide `Classical.choice`, `sorry`, `native_decide`, or vacuous hypotheses?**
   - *Test executed:* `lean/VerifyAxioms.lean` (`38/38` strictly in `[]` or `[propext, Quot.sound]`), `lean/NonVacuity.lean` (`6` constructive witnesses), `lean/AdversarialTests.lean` (`6` boundary sharpness proofs), all `6` independent Lean kernels, and `2` live negative tamper tests (`sorry` injection + deleting `Link3.coeff_mul_pair_cancel`).
   - *Disposition:* **Mitigated & verified** (`results/six_kernel_report.json`).

2. **Attack: Did any figure annotation or prose claim drift from computed exact values?**
   - *Finding caught & fixed:* During visual inspection of `fig1` (`bug`), the draft annotation for $C_5$ listed `-0.0258` instead of exact `-0.1455`; during visual inspection of rendered PDF page 12 (`bug`), Link 6 prose counted "five mutually exclusive lexical modes" while enumerating six states (`normal` + 5 non-normal modes); during `blueprint/README.md` audit (`error`), initial draft footprints wrote `[]` where exact `VerifyAxioms.lean` reports `[propext, Quot.sound]`.
   - *Disposition:* **All 3 fixed & re-verified** against live rendered PNGs and `results/lean_axioms_verbatim.txt`.

3. **Attack: Could our automated test suite accidentally leak an embargoed string or fail to catch a prohibited legal attribution?**
   - *Finding caught & fixed:* `tests/test_all.py` initially matched its own `__pycache__/*.pyc` bytecode (`bug`). Fixed by escaping `\u00ab` and skipping `__pycache__`/`.pyc`, and added `test_no_forbidden_llc_legal_attribution`.
   - *Disposition:* **13/13 pytest passing (`0.85s`)**.

4. **Attack: Could any bibliographic citation be hallucinated or have a dead DOI?**
   - *Finding caught & fixed:* Live Crossref API verification caught `macwilliams1969` draft typo `...161` -> `...160` (`error`) and dropped an unverified secondary candidate.
   - *Disposition:* **7/7 Crossref DOIs + 5/5 MathOverflow API records live-verified (`0` retractions)**.

5. **Attack: Are numerical diagnostics or deterministic PRNGs overstated as proofs or hardware quantum randomness?**
   - *Disposition:* **No.** Strictly quarantined in Layer 3 (`LIMITATIONS.md`, `paper/main.tex` Table 3 & Section 10, `results/{moonlab,qgtl,qrng}_receipt.json`).
