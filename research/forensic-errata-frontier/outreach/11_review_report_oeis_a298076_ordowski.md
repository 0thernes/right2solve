### Problem or step id

oeis-a298076

### Finding

An accepted proof only exploits a loophole

### Pull request concerned (if any)

#30495

### Evidence

**Erratum E15 (`F12`) — Negative-Base `.natAbs` Sign-Flip Loophole (`b = -2, n = 4`) vs. Complete Universal Resolution & Positive-Base Cyclotomic Counterexamples (`(12, 12)` and `(72, 8)`)**

In `proofs/oeis-a298076.lean` (commit `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`, 2 lines, `@rexmhall09`, `62` pts, `outcome = "open"`), `OMA.disproof` refutes ONLY the forward direction (`→`) of T. Ordowski's 2018 conjecture by instantiating `b = -2, n = 4`, where `((-2)^4 - 1) / (-2 - 1) = -5` is negative and `.natAbs` flips `-5` to `+5` (so its positive divisors `1, 5 ≡ 1 mod 4`, while `|-2|^4 % 4 = 0 ≠ 2`).

In zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 (`LtsErrata.OrdowskiA298076Resolution`, 26 proved theorems, strictly `[propext, Quot.sound]`, `leanchecker --fresh` verified), we establish the complete mathematical picture:

1. **Forward Direction is UNIVERSALLY TRUE for ALL Positive Bases $b \ge 2$ (`ordowski_forward_universal_pos_base`):**
   For every $b \ge 2$ and every $n \ge 2$, $(\forall d \mid \frac{b^n - 1}{b - 1},\ d \equiv 1 \pmod n) \implies b^n \equiv b \pmod n \land (\forall p \mid n,\ \forall q \mid \frac{b^p - 1}{b - 1},\ q \equiv 1 \pmod n)$. Thus the upstream forward-direction refutation is strictly impossible for any positive base $b \ge 2$.
2. **Universal Negative-Base Even-$n$ Sign-Flip Law (`ordowski_neg_base_even_n_sign_flip_law`):**
   For every $k \ge 2$ and every even $n = 2m \ge 4$, setting $b = -k$ forces $\frac{k^n - 1}{k + 1} \equiv 1 \pmod n \implies k^n \equiv k + 2 \not\equiv k \pmod n$, explaining `(b = -2, n = 4)` universally.
3. **Genuine Positive-Base Refutation of the Reverse Direction (`←`) via Omitted Cyclotomic Factors $\Phi_4, \Phi_6$ (`ordowski_positive_base_refutation_12_12`, `ordowski_positive_base_refutation_72_8`):**
   Ordowski's RHS checks only prime divisors $p \mid n$ ($\Phi_p(b)$) and omits composite proper divisors $d \mid n$ ($\Phi_4(b) = b^2+1$, $\Phi_6(b) = b^2-b+1$). Even strictly for positive bases $b \ge 2$, the conjecture fails at:
   - **`(b = 12, n = 12)`** (minimal positive base): $12^{12} \equiv 12 \pmod{12}$, prime divisors $p \in \{2, 3\}$ yield primes $13, 157 \equiv 1 \pmod{12}$, yet $5 \mid \Phi_4(12) \mid \frac{12^{12}-1}{11}$ and $7 \mid \Phi_6(12) \mid \frac{12^{12}-1}{11}$.
   - **`(b = 72, n = 8)`** (minimal composite $n$): $72^8 \equiv 72 \pmod 8$, unique prime $p = 2$ yields prime $73 \equiv 1 \pmod 8$, yet $5 \mid \Phi_4(72) \mid \frac{72^8-1}{71}$.

A prepared positive-base drop-in at `(b = 12, n = 12)` is included at `lts-compat/proofs/oeis-a298076.lean` in `https://github.com/0thernes/right2solve`.

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
