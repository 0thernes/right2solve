<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `mo-331165` — Degenerate constant density witness ($\rho \equiv 1, \nabla\rho \equiv 0$) left `confirmed`

- **Problem or step id:** `mo-331165` (`https://lefttosolve.com/p/mo-331165`, MathOverflow #331165, Raphael J. F. Berger)
- **Finding:** `An accepted proof only exploits a loophole` / `The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)`
- **Pull request concerned:** `#24394` (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. On `main` at commit `c9fb3b6d`, `proofs/mo-331165.lean` (5 lines) sets constant density $\rho \equiv 1$ ($\nabla\rho \equiv 0$) and constant velocity $v \equiv e_1$. Because $\nabla\rho = 0$ identically, $v$ cannot be a scalar multiple of $\nabla\rho$ trivially, without testing the actual PDE geometry of non-constant positive densities.
2. The review note in `content/open_review.json` notes the constant-$\rho$ degeneracy yet leaves the entry `confirmed`.

## Constructive Resolution

1. **Tighten statement hypotheses:** Require $\nabla\rho(x) \ne 0$ (non-constant positive density) and $v(x) \ne 0$.
2. **Exact PDE characterization & infinite everywhere-orthogonal smooth family (`lean/LtsSpectralAtlas/Link4_SolenoidalCurrents.lean`):**
   - For every differentiable scalar density $\rho$ and vector field $v$ (formalized algebraically via exact 1-jets over $\mathbb{Z}$ with zero `Classical.choice`),
     $$\nabla\cdot(\rho(B\times v)) = -B \cdot \nabla\times(\rho v),$$
     so $\nabla\cdot(\rho(B\times v)) = 0$ for all constant $B \ne 0$ if and only if $\nabla\times(\rho v) = 0$ (equivalently $v \times \nabla\rho = \rho(\nabla\times v)$).
   - For every nonzero $\alpha, \beta \in \mathbb{Z}$, the smooth rational everywhere-positive family
     $$\rho_\alpha(x,y,z) = 1 + \alpha^2 x^2 \ge 1, \qquad v_{\alpha,\beta}(x,y,z) = \left(0,\; \frac{\beta}{1 + \alpha^2 x^2},\; 0\right)$$
     satisfies $\nabla\rho_\alpha = (2\alpha^2 x, 0, 0) \ne 0$ (for $x \ne 0$), $\rho_\alpha v_{\alpha,\beta} = (0,\beta,0)$ (curl-free, hence $\nabla\cdot(\rho_\alpha(B\times v_{\alpha,\beta})) \equiv 0$ for every $B$), and $v_{\alpha,\beta} \cdot \nabla\rho_\alpha \equiv 0$ (**strictly orthogonal everywhere**, refuting $v \parallel \nabla\rho$ in the strongest non-degenerate sense).
