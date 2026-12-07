### Problem or step id

arxiv-2610.17046

### Finding

The problem was already settled elsewhere (paper, OEIS, MathOverflow, earlier proof)

### Pull request concerned (if any)

#164101

### Evidence

**Prior-Work Collision (`arxiv-2610.17046`, `#164101`) & Live 2026-12-07 Ledger Audit (Erratum E14)**

1. **Prior-Work Collision on `arxiv-2610.17046` (PR `#164101`, `@LocalSymmetry`, `outcome = "pending"`, 60 pts, submitted `2026-12-04T21:06:27Z UTC`):**
   - The underlying problem (*Discrete total variation under the multinomial, Part 2: variance under the uniform null*) was already solved and archived prior to PR `#164101` by Alexander Stephen Donahue (machine-checked proof dated 20 Nov 2026; permanent Zenodo archive DOI `10.5281/zenodo.24618574`, published 28 Nov 2026—six days before `#164101`).
   - Cross-reference existing community discussion in `lefttosolve2/open-math-agents#194711`.

2. **Live 2026-12-07T12:29:33Z UTC Ledger Conservation & Queue-Collapse Context (Erratum E14, machine-checked with ZERO axioms `[]` in `LtsErrata.LiveCensus20261207`):**
   - Across all **48,938** merged entries (`1,378,986` total points, `1,456` unique contributors) in `https://lefttosolve.com/api/solved`:
     - `step`: `19,161` (`39.15%`, `89,327` pts)
     - `pending`: `16,325` (`33.36%`, `751,739` pts = `54.51%` of all points; surged `+8,067` / `+97.69%` in 48 hours from `8,258`)
     - `known`: `8,350` (`17.06%`, `303,896` pts)
     - `open`: `3,093` (`6.32%`, `139,966` pts = `10.15%` of all points; `88.20%` OEIS)
     - `misstated`: `1,927` (`3.94%`, `93,865` pts retained; grew by only `+9` in 48 hours)
     - `warmup`: `82` (`0.17%`, `193` pts)
   - **Non-confirmed-open point share** reached `1,239,020 / 1,378,986 = 89.85%`.
   - **7 of the Top-25 leaderboard contributors** (including global `#1 @faddat` with `114,682` pts, plus `#3 @AndrewG179`, `#8 @kent234535`, `#11 @Interne52105110`, `#14 @pankajarm`, `#19 @bigdegenenergy`, `#23 @cdev9`) hold **0 confirmed-open solves** (`287,399` combined points = `20.84%` of the entire platform).

**Suggested Improvements:**
- Resolve `arxiv-2610.17046` (`#164101`) as `known` (prior Zenodo DOI `10.5281/zenodo.24618574`).
- Separate unreviewed `pending` points and `misstated` points from confirmed `open` leaderboard rankings so unverified volume cannot dominate the global Top 25.

Full frozen census JSON, SHA-256 manifest, and zero-axiom Lean 4.35.0 proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
