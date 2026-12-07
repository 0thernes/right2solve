### Problem or step id

mo-331165

### Finding

An accepted proof only exploits a loophole

### Pull request concerned (if any)

#24394

### Evidence

`proofs/mo-331165.lean` (6 lines, PR `#24394`, `@Genbox`, `outcome = "open"`, 62 pts on 2026-12-07T12:29:33Z UTC; audited on commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0`) refutes `statements/mo-331165.lean` using constant density $\rho \equiv 1$, where $\nabla \rho \equiv 0$ trivially everywhere.

In `LtsErrata.SolenoidalCurrentPDE` (zero-Mathlib Lean 4.35.0), we formalize the exact algebraic $1$-jet vector-calculus characterization and construct a smooth, strictly positive, rapidly decaying physical counterexample:

1. **Complete Equivalence (`solenoidal_for_all_B_iff_curl_zero`):**
   $\nabla \cdot (\rho (B \times v)) = -B \cdot (\nabla \times (\rho v))$ universally, hence $(\forall B \neq 0,\ \nabla\cdot(\rho(B\times v)) = 0) \iff \nabla\times(\rho v) = 0$.
2. **Strictly Positive, Rapidly Decaying Counterexample (`mo331165_decaying_counterexample_at_010`, `decaying_counterexample_uniform_bounds`):**
   Set $S = 1 + x^2 + y^2 + z^2$, $\rho = S^{-1} > 0$, $\phi = x S^{-2}$, and $v = \rho^{-1} \nabla \phi$. Then $\rho > 0$ globally, $\rho(r), |v(r)| = O(r^{-2}) \to 0$, $\nabla \times (\rho v) \equiv 0$ identically everywhere, yet at $(0, 1, 0)$ we have $v = (1/2, 0, 0) \perp (0, -1/2, 0) = \nabla \rho \neq 0$.

Tightening `statements/mo-331165.lean` to require non-constant strictly positive decaying $\rho$ eliminates the trivial constant-density witness while keeping the statement faithfully refuted.

Repository & Lean 4.35.0 proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
