<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue (@0thernes) -->

### Problem
1. Unchecked `autoImplicit`, unreviewed `Or.inr` disproofs of weakened formalizations (cf. `mo-474314`), and single-kernel verification allow soundness/fidelity defects to enter `open_review.json` (`6,736 / 9,835 = 68.49%` non-confirmed).
2. `tools/proposal_vote.py:159` contains two ordering defects blocking young-account maintainers and `/object` voters (machine-checked in Lean 4 + TLA+ in `0thernes/right2solve`).

### Measured impact
Across `827` merged proofs on OMA HEAD `9db35619`, `100%` lack explicit `set_option autoImplicit false` guards where required, and `tools/proposal_vote.py` produces `300` profile disagreements eliminated by the ordering fix.

### Proposed change
Enforce `-DautoImplicit=false`, flag `Or.inr` disproofs for mandatory statement-fidelity audit, run independent `leanchecker --fresh`, and apply the `proposal_vote.py` ordering patch. Ready-to-review patches in https://github.com/0thernes/right2solve.

### Risks
Adds ~5-15s verification overhead per proof in CI; strictly reduces false positives without rejecting valid proofs.

### Security review
- [x] I understand that my code will be reviewed by a maintainer before any merge, and that security problems are reported privately (SECURITY.md), not here.
