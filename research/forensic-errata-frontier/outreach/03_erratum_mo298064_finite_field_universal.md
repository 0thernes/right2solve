### Problem or step id

mo-298064

### Finding

An accepted proof only exploits a loophole

### Pull request concerned (if any)

#24510

### Evidence

Currently `proofs/mo-298064.lean` (PR `#24510`, `@yhay81`, `outcome = "open"`, 62 pts on 2026-12-07T12:29:33Z UTC; audited on commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0`) disproves `statements/mo-298064.lean` (`|S_0(t, m)| ≥ |S_a(t, m)|` for symmetric $m \times m$ matrices of rank $t$ and trace $a$ over finite fields) solely via the degenerate $1 \times 1$ matrix `[1]` over $\mathbb{F}_2$ ($m = t = 1$, where trace $0$ forces rank $0$).

To establish whether the conjecture genuinely fails in non-degenerate dimensions $m \ge 2$ over **every** prime field $\mathbb{F}_p$, we proved the complete universal classification in zero-Mathlib Lean 4.35.0 (`LtsErrata.FiniteFieldTraceRank.mo298064_refuted_every_prime_m2`):

- Via the exact stereographic parametrization $x(t) = a(1+t^2)^{-1}, y(t) = t x(t)$, for every prime $p$ and $a \in \mathbb{F}_p^\times$:
  $$|S_a(1, 2)| + \#\{t \in \mathbb{F}_p : t^2 + 1 = 0\} = p + 1, \qquad |S_a(2, 2)| = p^2 - |S_a(1, 2)|.$$
- **Char 2 ($p = 2$):** $|S_0(1, 2)| = 1 < 2 = |S_1(1, 2)|$.
- **$p \equiv 3 \pmod 4$:** $|S_0(1, 2)| = 0 < p + 1 = |S_a(1, 2)|$.
- **$p \equiv 1 \pmod 4$:** At $t = 1$ the inequality reverses ($2(p-1) > p-1$), whereas at $t = 2$ we have $|S_0(2, 2)| = (p-1)^2 < p^2 - p + 1 = |S_a(2, 2)|$ (exact gap $+p$).
- **Dimension $m = 3, t = 1$:** Kernel-certified $|S_0(1, 3)| = 8 < 9 = |S_a(1, 3)|$ over $\mathbb{F}_3$ and $24 < 25$ over $\mathbb{F}_5$ (`sym3_rank1_certified_p3_p5`), cross-verified exhaustively over 16.6+ million finite-field symmetric matrices through $p = 13$ in Safe Rust, Zig, ISO C11 + x86-64 NASM, C++23, Eshkol, and Python.

Adding `2 ≤ m` to `statements/mo-298064.lean` closes the trivial $1 \times 1$ loophole while preserving the genuine refutation across every prime field.

Full Lean 4.35.0 proofs and six-language oracle suite:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
