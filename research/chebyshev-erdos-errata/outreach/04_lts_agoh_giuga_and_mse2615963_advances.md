# Constructive Mathematical Contributions: Stronger Zero-`Classical.choice` Lean 4 Proofs for `AgohGiuga.R2.H1` and `mse-2615963`

- **Repository & Commit Pinned:** `lefttosolve2/open-math-agents` @ `bbb6516520f25cab040f7d79443838f3ec29202c`
- **Upstream Targets Strengthened:**
  1. `reductions/AgohGiuga.agoh_giuga.variants.giuga.R2.lean` (`H1`: currently proves `Odd ω(n)`, `37 ≤ ω(n)`, `1 ≤ k` for $3 \mid n$ odd strong Giuga numbers)
  2. `statements/mse-2615963.lean` & reductions `R1..R3` (currently rule out even $r \le 4$)
- **Code License:** Apache-2.0 (freely adaptable into LTS / Mathlib with attribution)

## 1. Agoh–Giuga $3 \mid n$ Parity Law & Quarter-Dyadic Jump (`AgohGiugaParity.lean`)
In LTS's `AgohGiuga.R2.H1`, the automated proof established `Odd ω(n)` and `37 ≤ ω(n)` with `1 ≤ k`, leaving the $k = 1$ regime open. Observing that every $n/p_i$ is odd for odd $n$ yields our **Signed-Giuga Parity Law** ($k \equiv \omega(n) - 1 \pmod 2$), which immediately gives:
- **`agoh_giuga_mod3_kills_k_eq_1`:** For every odd strong Giuga number divisible by 3, **`2 ∣ k` and `2 ≤ k`**, completely eliminating the $k = 1$ case!
- **`agoh_giuga_mod3_omega_ge_4097`:** Combining $k \ge 2$ with $p \equiv 5 \pmod 6$ for all $p > 3$ dividing $n$ and 10 octaves of pure rational quarter-dyadic telescoping ($\frac{1916}{2805} + 10 \cdot \frac{125312}{957145} < 2$), we prove unconditionally in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 that **$\omega(n) \ge 4{,}097$** (>110× stronger than LTS's `37 ≤ ω(n)`!).
- **Certified Computational Extension:** Safe Rust (`#![forbid(unsafe_code)]`) and C++20 (`__int128`) prime sieving of all $332{,}384$ admissible primes up to $p \le 10^7$ gives exact upper bound $1.508353193883051 < 2$, certifying **$\omega(n) \ge 332{,}385$**.

## 2. Mod-3 Sign-Locking & Even-`r` Impossibility for `mse-2615963` (`ChebyshevSignedGiuga.lean`)
For the Signed-Giuga system $p_i \mid (n/p_i - \epsilon_i)$ and $(p_i - \epsilon_i) \mid (n - 1)$:
- **`strong_signed_giuga_mod3_sign_lock`:** Whenever $3 \mid n$, no prime factor $q \mid n$ can divide $p_i - \epsilon_i$ (else $q \mid n$ and $q \mid n - 1$). Taking $q = 3$ locks every sign for $p_i > 3$: $p_i \equiv 1 \pmod 3 \implies \epsilon_i = -1$ and $p_i \equiv 2 \pmod 3 \implies \epsilon_i = +1$.
- **`strong_signed_giuga_mod3_no_even_le_35` & `strong_signed_giuga_no_even_le_26`:** Separating $3 \mid n$ (where Mod-3 Sign-Locking splits the harmonic bound by residue class mod 3) from $3 \nmid n$ (where all $p_i \ge 5$) proves unconditionally in zero-Mathlib Lean 4.35.0 that **NO `mse-2615963` counterexample exists for any even $r \le 26$** (and none with $3 \mid n$ for any even $r \le 35$ — 6.5× beyond LTS's $r \le 4$!).
- **Explicit Odd-`r` Bare Witnesses:** We also formalize $105 = 3 \cdot 5 \cdot 7$ and $58{,}476{,}705 = 3 \cdot 5 \cdot 7 \cdot 103 \cdot 5407$ as valid bare Signed-Giuga ($M = 0$) solutions, and formally refute both as `StrongSignedGiuga` solutions via Mod-3 Sign-Locking (`strong_signed_giuga_105_refuted`, `five_prime_witness_killed_by_mod3_lock`).

All proofs compile cleanly in Lean 4.35.0 with zero `Classical.choice` and pass all 6 independent kernels (`lake`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`).
