### Problem or step id

oeis-a221902.R1 (9-problem euler_mersenne ring + oeis-a161323.R1)

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

#79662 (#81406, #81424, #79621, #79604, #79591, #78218, #79636, #124820)

### Evidence

While auditing `wiki.lefttosolve.com/api/frontier` (build `bbb6516520f25cab040f7d79443838f3ec29202c`) and the live 2026-12-07T12:29:33Z `/api/solved` ledger, we identified two reduction-splitting patterns (`@loopstudioapp`) where one branch is arithmetically vacuous (empty mod-3 residue image) or a classical 18th-century theorem while the complementary branch carries the full unsolved conjecture:

### 1. Nine-Member `euler_mersenne` Mod-3 Vacuity Ring (Erratum E05)
All nine reductions (`oeis-a221902`, `a243888`, `a217494`, `a221903`, `a217496`, `a217498`, `a243957`, `a217500`, `a217621`) share the exact quadratic family:
$$f_m(n) = 2n^2 + (8m + 2)n + (4m - 1), \qquad m \in \{1, 3, 4, 5, 6, 7, 8, 9, 11\}.$$
Modulo $3$ (`LtsErrata.Mod3QuadraticVacuityRing.all_nine_wiki_euler_mersenne_vacuous`):
- When $3 \mid m$ (`a243888`, `a217496`, `a217500`), $f_m(n) \equiv 2(n-1)^2 \in \{0, 2\} \pmod 3$, so branch `H1` (`f_m(n) % 3 = 1`) is **vacuously true**.
- When $3 \nmid m$ (the other 6 targets), $f_m(n) \in \{0, 1\} \pmod 3$, so branch `H2` (`f_m(n) % 3 = 2`) is **vacuously true**.

As of 2026-12-07T12:29:33Z UTC, six of these vacuous mod-3 branches have already awarded **17 points each (`102` total points)**: `oeis-a243888.R1.H1` (`#81406`), `oeis-a243957.R1.H2` (`#81424`), `oeis-a217621.R1.H2` (`#79621`), `oeis-a217498.R1.H2` (`#79604`), `oeis-a217494.R1.H2` (`#79591`), and `oeis-a217500.R1.H1` (`#78218`); two more (`oeis-a221902.R1.H2` `#79662` and `oeis-a221903.R1.H2` `#79636`) merged at 0 pts, and `oeis-a217496.R1.H1` remains open.

### 2. Euler 1747 Mod-4 Odd-Perfect Split (`oeis-a161323.R1`, Erratum E06)
`reductions/oeis-a161323.R1.lean` splits "no odd perfect number" into `n % 4 = 1 → False` (the entire open Odd Perfect Number conjecture) and `n % 4 = 3 → False` (`oeis-a161323.R1.H2`, merged in `#124820`), which is Euler's 1747 theorem (proved constructively in `LtsErrata.Mod3QuadraticVacuityRing.euler_1747_odd_perfect_mod4`).

**Suggested Improvements:**
- Reject congruence-splitting reductions where one branch has an empty residue image (`mod 3`, `mod 4`, etc.), and close `oeis-a217496.R1.H1`.
- Re-enable `step-disproofs-enabled` (V6) or add a lightweight residue-vacuity checker to reduction review.

Full zero-Mathlib Lean 4.35.0 proofs and Zig/Rust cross-verification:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
