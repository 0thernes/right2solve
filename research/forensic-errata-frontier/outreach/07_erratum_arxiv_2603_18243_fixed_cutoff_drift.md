### Problem or step id

arxiv-2603.18243

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

GuillaumeBAUD-coder/open-math-agents#8540

### Evidence

While auditing `statements/arxiv-2603.18243.lean` (credit `@rleshner`; solved in `GuillaumeBAUD-coder/open-math-agents#8540` by `@eliayousf`, `outcome = "open"`, 89 pts on 2026-12-07T12:29:33Z UTC), we found a formalization drift between `arXiv:2603.18243` (Corollary 3.16 / Conjecture 3.17, Hyman) and the Lean statement:

- In `arXiv:2603.18243`, Corollary 3.16 parameterizes persistence (`B-EQUI-PERS`) by sample depth $N$ (with the abstract explicitly observing that empirical frequency drops from $8.4\%$ at $N = 10^4$ to $5.3\%$ at $N = 2\cdot 10^5$ as $N$ grows).
- `statements/arxiv-2603.18243.lean` hardcodes `N = 10000` inside `persistent 10000` before taking `Tendsto ... atTop (𝓝 (1/12))` as $B \to \infty$.
- For **any** fixed $N$, every integer $b$ in a contiguous block $[10^r + 1, 10^r + \lfloor \delta \cdot 10^r \rfloor]$ near $10^r$ has tiny fractional part $\{\log_{10}(b)\}$, making the first partial quotient $a_1 > N \log N$ while $q_0 = 1 \le N$.
- In `LtsErrata.NonDegenerateInsuranceAndVerifier.fixed_cutoff_block_density_obstruction` (zero-Mathlib Lean 4.35.0), we prove in exact arithmetic that any predicate holding on contiguous blocks of fixed relative width $\delta = p/q > 0$ cannot stay within $\varepsilon < (1 - L)\delta / (2 + \delta)$ of any limit $L < 1$ (e.g., for $L = 1/12, \delta = 10^{-5}$, $\varepsilon = 1/250{,}000$ is impossible).

Thus the disproof of `statements/arxiv-2603.18243.lean` refutes only the fixed-$N = 10{,}000$ transcription, whereas the properly scaled joint-limit formulation of Hyman's Conjecture 3.17 remains open. We recommend marking `statements/arxiv-2603.18243.lean` as a fixed-$N$ mis-statement and opening a corrected statement capturing the joint scaling of $N$ and $B$.

Repository & Lean 4.35.0 proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
