---
target_repo: lefttosolve2/open-math-agents
template: ""
labels: []
title: "Constructive Advances (Apache-2.0): Stronger Zero-Choice Lean 4.35.0 Proofs for AgohGiuga.R2.H1 (k>=2, omega>=4097) and mse-2615963 (even r<=26 / 35)"
problem: "AgohGiuga.R2.H1 & mse-2615963"
kind: "Constructive Mathematical Improvement (non-PR Issue)"
pr: ""
---

### Summary
In addition to our errata audit, we publish Apache-2.0, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 theorems (independently checked across 6 Lean kernels and 8 polyglot computational stacks) in `https://github.com/0thernes/right2solve` (`research/chebyshev-erdos-errata/lean/LtsChebyshevErdos/`) that strictly strengthen two active LTS targets:

1. **`AgohGiuga.agoh_giuga.variants.giuga.R2.H1` (`AgohGiugaParity.lean`):**
   - Upstream currently establishes `Odd ω(n)`, `37 ≤ ω(n)`, and `1 ≤ k` for odd strong Giuga numbers with $3 \mid n$.
   - **`agoh_giuga_mod3_kills_k_eq_1`:** Proves **`2 ∣ k` and `2 ≤ k`**, completely eliminating the $k = 1$ regime via our Signed-Giuga Parity Law ($k \equiv \omega(n) - 1 \pmod 2$).
   - **`agoh_giuga_mod3_omega_ge_4097`:** Proves unconditionally **$\omega(n) \ge 4{,}097$** (>110× stronger than LTS's `37 ≤ ω(n)`) via 10 octaves of rational quarter-dyadic telescoping ($\frac{1916}{2805} + 10 \cdot \frac{125312}{957145} < 2$).
   - Certified Safe Rust (`#![forbid(unsafe_code)]`) and C++20 (`__int128`) prime sieving through $p \le 10^7$ extends the bound to **$\omega(n) \ge 332{,}385$** (exact upper bound $1.508353193883051 < 2$).

2. **`mse-2615963` (`ChebyshevSignedGiuga.lean`):**
   - Upstream reductions currently rule out even $r \le 4$.
   - **`strong_signed_giuga_mod3_sign_lock`:** Proves that whenever $3 \mid n$, every prime $p_i > 3$ has its sign locked by $p_i \bmod 3$ ($p_i \equiv 1 \pmod 3 \implies \epsilon_i = -1$; $p_i \equiv 2 \pmod 3 \implies \epsilon_i = +1$).
   - **`strong_signed_giuga_no_even_le_26` & `strong_signed_giuga_mod3_no_even_le_35`:** Unconditionally rules out ALL even $r \le 26$ (and ALL even $r \le 35$ when $3 \mid n$ — 6.5× beyond LTS's $r \le 4$).
   - Also formalizes bare Signed-Giuga ($M = 0$) witnesses `105 = 3·5·7` and `58,476,705 = 3·5·7·103·5407` and formally refutes both as `StrongSignedGiuga` solutions via Mod-3 Sign-Locking.
