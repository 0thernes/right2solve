<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `mo-107437` — Golf overwrite replaced reviewed $C_4$ refutation with degenerate $n=1, A=0$ zero matrix

- **Problem or step id:** `mo-107437` (`https://lefttosolve.com/p/mo-107437`, MathOverflow #107437)
- **Finding:** `An accepted proof only exploits a loophole` / `The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)`
- **Pull request concerned:** `#35021` (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. **Review-to-`main` drift (`content/open_review.json` vs. `proofs/mo-107437.lean`):**
   - `content/open_review.json` records `mo-107437` as `confirmed`, describing a non-degenerate counterexample using the strongly connected directed 4-cycle $C_4$ with purely imaginary eigenvalues $\lambda = \pm i$.
   - On `main` at commit `c9fb3b6d`, `proofs/mo-107437.lean` is a 5-line proof instantiating the trivial 1-vertex edgeless graph ($n = 1$, $A = 0$, $M(0) = 0$) with no nonzero eigenvalues (vacuously/degenerately discharging the negated quantifier).
2. **Root Cause:**
   - The `tools/prooflen.py` shortest-proof replacement rule allows a shorter degenerate witness to overwrite a previously reviewed non-degenerate proof on `main` without invalidating or re-queuing its `confirmed` verdict in `content/open_review.json`.
   - Additionally, `statements/mo-107437.lean` permits $n = 1$ with $A = 0$ (no directed edges).

## Constructive Resolution

1. **Tighten statement hypotheses:** Require $n \ge 2$ and nontrivial strong connectivity (every vertex has positive out-degree and in-degree, with a directed path between every ordered pair).
2. **Non-degenerate machine-checked solution (zero-Mathlib, zero-`Classical.choice` Lean 4.35.0):**
   In `lts-spectral-errata-atlas` (`lean/LtsSpectralAtlas/Link1_ZhangBlockMatrix.lean`), we prove:
   - Universal $2\times 2$ quadratic pencil lift $P_{d,\mu}(\lambda) = \lambda^2 - (2d-\mu)\lambda + (d-\mu)^2$ for every $d$-regular digraph;
   - Exact homogeneous quartic Hurwitz stability curve $H_{\mathrm{Zhang}}(R,u,y) = (3u^2 + R^2)y^2 - u^2(R+u)^2 = 0$ and unit-circle factorization $H_{\mathrm{Zhang}} = 2u(R-u)(2u^2 + R^2)$ showing $C_2, C_3$ are strictly stable, $C_4$ is marginal at $\lambda = \pm i$, and every $C_n$ ($n \ge 5$) is strictly unstable ($\RePart\lambda < 0$);
   - Explicit nonzero Gaussian-integer eigenvectors $w_{\pm} \in \mathbb{Z}[i]^8$ for loopless strongly-connected $C_4$ with $M(C_4)w_{\pm} = (\pm i)w_{\pm}$;
   - Exact shifted characteristic polynomial $\det(sI + M(C_n)) = (s+1)^{2n} - L_n(s) + 1$ and exact $C_5$ Routh–Hurwitz minor $H_7 = -19{,}411{,}405{,}625 < 0$ ($\min\RePart\lambda \approx -0.1455$).
3. **Process safeguard:** Invalidate or require re-review of `open_review.json` entries whenever a proof-golf pass replaces the merged witness on `main`.
