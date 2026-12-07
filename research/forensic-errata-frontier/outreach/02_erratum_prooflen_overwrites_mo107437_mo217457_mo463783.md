### Problem or step id

mo-107437 (also affects mo-217457 and mo-463783)

### Finding

An accepted proof only exploits a loophole

### Pull request concerned (if any)

#35021 (also #28432 for mo-217457, #33235 for mo-463783)

### Evidence

While auditing `content/open_review.json` against the actual Lean files on `main` (`db57a046e3d54f637d35d9d9bae73afc8a145fe0`, re-confirmed `outcome = "open"` on 2026-12-07T12:29:33Z UTC), we found three confirmed cases where shortest-proof golfing (`prooflen.py`) silently overwrote a reviewed proof without invalidating its `open_review.json` record—introducing degenerate boundary loopholes on two of them:

1. **`mo-107437` (`#35021`, `@koolkao`, 62 pts — Erratum E01):**
   - `content/open_review.json` (`confirmed`) states: *"It is refuted by the directed 4-cycle, where M has eigenvalue i."*
   - Actual `proofs/mo-107437.lean` (6 lines) instantiates only the degenerate `1`-vertex graph `n = 1, A = 0` (`blockM 0 = 0_{2×2}`, charpoly `X^2`, so `roots.erase 0` still retains `0`).
   - **Our Universal Resolution (`LtsErrata.DigraphSpectralDichotomy`):** We prove the complete directed-cycle spectral dichotomy via the exact Routh–Hurwitz factorization $H(c) = -2c(1-c)(2(c-1)^2 + 1)$: $C_2, C_3$ lie strictly in the open right half-plane; $C_4$ has an explicit Gaussian-integer ($\mathbb{Z}[i]$) eigenvector with eigenvalue $-i$; and **every $C_n$ ($n \ge 5$)** has a strict open left-half-plane eigenvalue ($\operatorname{Re}(\lambda) < 0$), with an exact $\mathbb{Z}[\sqrt{5}]$ certificate for $C_5$ ($\min\operatorname{Re}(\lambda) \approx -0.1455$).

2. **`mo-217457` (`#28432`, `@ricnov`, 62 pts — Erratum E02):**
   - `content/open_review.json` (`confirmed`) describes a *"~1000-line random-walk / substochastic-matrix argument"* that *"also proves weak monotonicity for independent claims."*
   - Actual `proofs/mo-217457.lean` (13 lines) instantiates `Bernoulli(1/2) × {0} × {0}` (two claims identically zero, yielding only equality `D_1(0) = D_1(1) = 1`).
   - **Our Non-Degenerate & Full-Support Resolution (`LtsErrata.NonDegenerateInsuranceAndVerifier`):** Against the exact literal `OMA.S_mo_217457` recurrence, we certify BOTH:
     - a non-degenerate comonotonic PMF $W_1$ ($P(0,0,0) = P(1,1,1) = 1/2$, all three marginals $\mathrm{Bernoulli}(1/2)$) giving $D_1(3) = 1 < 4 = D_1(2)$ and $D_2(1) = -1 > -3 = D_2(0)$; and
     - a **strict full-support 8-corner positive PMF** $W_2$ ($P(0,0,0) = P(1,1,1) = 7/16$, all other 6 corners $1/48 > 0$) giving $D_1(3) = 144/49 < 36/7 = D_1(2)$ and $D_2(1) = -12/7 > -3 = D_2(0)$, strictly refuting even weak monotonicity under full positive support.

3. **`mo-463783` (`#33235`, `@rexmhall09`, 62 pts — Erratum E08):**
   - `open_review.json` describes `p = 3 - 3X^2, k = 4`, whereas `proofs/mo-463783.lean` on `main` uses `p = X^2 + 1, k = 5, z = (-1 + i√15)/4`.

**Suggested Fixes:**
1. Store `proof_sha256` inside each `open_review.json` entry and trigger re-review whenever `prooflen.py` overwrites a reviewed proof.
2. Tighten `statements/mo-107437.lean` (`n ≥ 2` / non-trivial strongly connected digraph) and `statements/mo-217457.lean` (non-degenerate marginals).

Full zero-Mathlib Lean 4.35.0 proofs (163 theorems, `leanchecker --fresh` verified) and polyglot cross-checks:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
