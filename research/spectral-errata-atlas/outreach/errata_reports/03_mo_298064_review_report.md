<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `mo-298064` — Degenerate $1\times 1$ witness ($m=t=1$ over $\mathbb{F}_2$) left `confirmed`

- **Problem or step id:** `mo-298064` (`https://lefttosolve.com/p/mo-298064`, MathOverflow #298064)
- **Finding:** `An accepted proof only exploits a loophole` / `The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)`
- **Pull request concerned:** `#24510` (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. On `main` at commit `c9fb3b6d`, `proofs/mo-298064.lean` (12 lines) instantiates $m = 1, t = 1$ over $\mathbb{F}_2$, where the unique rank-1 $1\times 1$ matrix is $M = [1]$ (trace $1$, leaving $0$ rank-1 trace-0 matrices).
2. Even the reviewer note in `content/open_review.json` acknowledges the witness is a $1\times 1$ edge case, yet the problem remains listed as `confirmed`.

## Constructive Resolution

1. **Tighten statement hypotheses:** Restrict to non-degenerate dimensions $m \ge 2$ (and track odd prime powers $q$ vs. characteristic $2$ explicitly).
2. **Complete exact mathematical law & non-degenerate formalization (`lean/LtsSpectralAtlas/Link3_SymMatrixTraceBias.lean`):**
   - For every odd prime power $q$ and dimension $m \ge 1$, the exact rank–trace bias $\Delta_q(m,t) = |S_0^{\mathrm{sym}}(t,m)| - |S_1^{\mathrm{sym}}(t,m)|$ obeys the closed-form generating polynomial
     $$G_{q,m}(X) = \sum_{t=0}^{m} \Delta_q(m,t) X^t = \prod_{k=1}^{m} (1 + c_k(q) X), \qquad c_{2r-1}(q) = -(\varepsilon_q q)^{r-1},\quad c_{2r}(q) = +(\varepsilon_q q)^r,$$
     with $\varepsilon_q = \chi(-1) = (-1)^{(q-1)/2}$.
   - We prove the invertible shear-congruence orbit bijection $P_c(u) B(v,N) P_c(u)^T$ (shifting trace by $+2c(u\cdot v)$, eliminating the $M_{00}=0, v\ne 0$ slice over odd $\mathbb{F}_q$), exact odd-dimension $\varepsilon_q$-independence, zero-sum conservation $G_{q,m}(1) = 0$, universal strict negative violations for **every** odd $q \ge 3$ (e.g., $\Delta_q(2,1) = -(q+1) < 0$ for $q \equiv 3 \pmod 4$, $\Delta_q(2,2) = -q < 0$ for $q \equiv 1 \pmod 4$, and $\Delta_q(3,2) = -q^2 < 0$ for all odd $q$), and the universal characteristic-2 identity $\mathbf{1}^T M \mathbf{1} \equiv \tr(M) \pmod 2$.
   - Exhaustively verified directly inside the Lean 4.35.0 kernel for $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ ($m \le 3$) and across all `231,592` symmetric matrices up to $(\mathbb{F}_2,5), (\mathbb{F}_3,4), (\mathbb{F}_4,3), (\mathbb{F}_5,3), (\mathbb{F}_7,3)$ with five-way bit-exact native parity (`70b782493fb2c2c6`).
