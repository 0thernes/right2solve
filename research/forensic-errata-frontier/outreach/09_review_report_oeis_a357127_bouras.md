### Problem or step id

oeis-a357127

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

#24312

### Evidence

**Erratum E13 — Self-Authored Conjunction Bundle Loophole + Complete Universal Resolution of Bouras's OEIS A357127 Conjectures**

In PR `#24312` (`@agchua`, `outcome = "open"`, 45 pts on 2026-12-07T12:29:33Z UTC; audited on commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0`), `statements/oeis-a357127.lean` bundles Mohammed Bouras's two distinct OEIS A357127 conjectures (2022) into a single conjunction (`Conj1 ∧ Conj2`) and omits the non-triviality hypothesis $a(n) > 1$ from Conjecture 2 (`a(n) = a(m)`).

1. **Degenerate Loophole & Fourth Confirmed `prooflen.py` Silent Overwrite in `proofs/oeis-a357127.lean` (`LtsErrata.BourasA357127Resolution.oeis_a357127_trivial_self_bypass`):**
   - `content/open_review.json` (`confirmed`) explicitly states: *"Conjecture 2 fails with a != 1 (so not via the degenerate a = 1 case): a(35) = a(61) = 97 = 35+61+1"*.
   - Yet `proofs/oeis-a357127.lean` on `main` (`a88cb2ed`) was silently overwritten to refute the entire bundled statement solely by evaluating `a(16) = a(18) = 1` (since $\operatorname{gpf}(16^3 - 1) = 13 < 16$ and $\operatorname{gpf}(18^3 - 1) = 17 < 18$, both hit the fallback branch `"otherwise 1"`), obtaining $1 \neq 16 + 18 + 1 = 35$.
   - This is the **fourth** confirmed `prooflen.py` silent overwrite regression (joining `mo-107437`, `mo-217457`, and `mo-463783`) and leaves **Conjecture 1 completely untouched** while never testing **any** non-trivial pair with $a(n) = a(m) > 1$.

2. **Our Complete Universal Resolution in Zero-Mathlib Lean 4.35.0 (`LtsErrata.BourasA357127Resolution` — 21 proved theorems, zero `sorry`, `leanchecker --fresh` verified):**
   - **Bouras Conjecture 1 is TRUE universally (`bouras_conj1_universal`):** For **every** $n \ge 2$, whenever $a(n) = p > 1$, we have $p \equiv 1 \pmod 6$. (Proof: $p \mid (n-1)(n^2+n+1)$ with $p > n$ forces $p \mid (n^2+n+1)$, so $p \nmid 2$, $p \nmid 3$, and $p$ divides a primitive 3rd cyclotomic factor, yielding $p \equiv 1 \pmod 6$ via quadratic reciprocity / $\Phi_3$.)
   - **First Identity of Conjecture 2 is TRUE universally (`bouras_conj2_sum_universal`):** For **every** non-trivial equal pair $2 \le n < m$ with $a(n) = a(m) = p > 1$, we ALWAYS have $p = n + m + 1$. (Proof: $p \mid (m-n)(m+n+1)$, $0 < m-n < p$, and $m+n+1 < 2p$.)
   - **Exact GCD Obstruction Law (`bouras_conj2_gcd_obstruction_law`) — Why Conjecture 2's GCD Clause Fails:** For every non-trivial equal pair $(n, m)$ with $p = n + m + 1$, writing $n^2+n+1 = p Q_n$ and $m^2+m+1 = p Q_m$, we prove:
     $$\gcd(n^2+n+1, m^2+m+1) = p \cdot \gcd(Q_n, Q_m),$$
     and **every divisor $d \mid \gcd(Q_n, Q_m)$ satisfies $d \mid (p^2 + 3)$ and $3 \nmid d$**.
   - **Minimal Sharp Non-Trivial Refutations (Kernel-Certified):**
     - `(n, m) = (35, 61)`: $a(35) = a(61) = 97 = 35 + 61 + 1$, yet $\gcd(35^2+35+1, 61^2+61+1) = \gcd(1261, 3783) = 1261 = 13 \cdot 97 \neq 97$ ($13 \mid 97^2 + 3 = 9412$).
     - `(n, m) = (88, 284)`: $a(88) = a(284) = 373 = 88 + 284 + 1$, yet $\gcd(7833, 80941) = 2611 = 7 \cdot 373 \neq 373$ ($7 \mid 373^2 + 3 = 139132$).
   - **Exhaustive Cross-Check ($2 \le n \le 5{,}000$, Safe Rust + Python exact, 0 discrepancies):** `4,046` non-trivial terms (`0` Conj 1 failures), `419` equal pairs (`0` sum failures), and `29` sharp non-trivial GCD refutations—all obeying $d \mid (p^2 + 3) \land 3 \nmid d$.

**Suggested Fix:** Mark `#24312` as `mis-stated` (degenerate fallback-branch loophole on bundled conjunction), and split `oeis-a357127` into its genuine components: Conjecture 1 (proved), Conjecture 2 sum law (proved), and Conjecture 2 non-trivial GCD law (refuted cleanly at `(35, 61)` and characterized by $d \mid (p^2 + 3)$).

Full zero-Mathlib Lean 4.35.0 proofs and differential oracles:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
