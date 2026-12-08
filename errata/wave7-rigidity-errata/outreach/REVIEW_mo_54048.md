# Review: mo-54048 — Dirac degeneracy loophole + Bernstein 5-point variety & 2^k hypercube rigidity repair

> **Status:** Staged polite non-PR `Review report` draft for manual submission via `https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml`. Never auto-posted.

- **Problem ID:** `mo-54048` (62 pts, pending)
- **Finding Category:** Loophole proof (`hole`) — degenerate Dirac probability measure satisfies every pairwise independence condition trivially
- **Reporter:** Alexander Stephen Donahue (`@0thernes`, ORCID `0009-0006-8168-9648`)

## Evidence Summary

1. **Degeneracy Loophole:** On `Fin 4`, any point-mass (Dirac) measure `dirac4 i` puts all mass on a single outcome, so every event has probability `0` or `1` and satisfies pairwise independence trivially (`LtsWave7.BernsteinRigidity.dirac_satisfies_every_independence_pair`, zero `Classical.choice`).
2. **Exact Classification & Repair (Constructive Lean 4.35.0, 6/6 independent kernels):**
   - `bernstein_fin4_exact_five_points`: The complete solution variety of Bernstein's pairwise-independence equations on the 4-point simplex consists of **exactly 5 points**: the 4 Dirac corners plus the unique isolated uniform interior point `(1/4, 1/4, 1/4, 1/4)`.
   - `bernstein_fin4_full_support_unique_uniform`: Requiring strict full support (`FullSupport4`) eliminates all 4 Dirac degeneracies and uniquely forces the uniform distribution.
   - `hypercube_pair_parity_forces_uniform_all_k`: Generalizes pair-parity rigidity to all finite hypercubes `{0,1}^k` for every $k \ge 2$.
3. **Independent Oracle Cross-Check:** Safe Rust (`#![forbid(unsafe_code)]`) exhaustively checked all **1,929,500** rational 4-point simplex distributions for denominators `D = 1..80`, confirming 320 Dirac solutions, 20 uniform interior solutions (`4 ∣ D`), and **0** spurious solutions.

## Suggested Upstream Fix
Add an explicit non-degeneracy / full-support hypothesis (`∀ x, 0 < μ {x}` or `0 < P(A) < 1`) to the formal statement of `mo-54048`.
