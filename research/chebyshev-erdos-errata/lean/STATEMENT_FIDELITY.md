# Statement Fidelity Mapping (`lean/STATEMENT_FIDELITY.md`)

Because `lts-chebyshev-erdos-errata` compiles strictly against Lean 4.35.0 `Init` (zero Mathlib) so all
37 theorems can be replayed across six independent kernels with zero `Classical.choice`, this file maps
every headline formal theorem verbatim to the audited upstream statements and explicitly flags every
modelling boundary.

## 1. Erdős #142 (`Erdos142Refutation.lean`)
- **Upstream Pinned Files:**
  - `open-math-agents/reductions/Erdos142.erdos_142.variants.lower.R8.lean` (`H2`)
  - `open-math-agents/reductions/Erdos142.erdos_142.variants.lower.R20.lean` (`H2`)
  - `open-math-agents/reductions/Erdos142.erdos_142.variants.lower.R21.lean` (`H2`)
- **Upstream Mathlib Definition:** `r k N = sSup { A.card | A ⊆ Icc 1 N ∧ IsAPFree k A }` (maximal cardinality of a subset of `{1, ..., N}` with no non-trivial $k$-term arithmetic progression).
- **Our Lean 4.35.0 Definition:** `r k N` computes the exact maximum cardinality over all $2^N$ bitmask subsets of `{0, ..., N-1}` (bijectively shift-isomorphic to `{1, ..., N}` via $x \mapsto x + 1$, preserving all arithmetic progressions $a + j d$ with $d > 0$).
- **Fidelity Status:** **Exact finite-domain equivalence.** Minimal counterexample `k = 4, N = 3` gives `r 4 3 = 3 > 2 = r 3 3` identically under `{1, 2, 3}` (the entire set `{1, 2, 3}` is 4-AP-free of size 3, whereas `{1, 2, 3}` itself is a 3-AP so every 3-AP-free subset has size $\le 2$).
- **Boundary on `R21.H2`:** `erdos142_R21_H2_refutation_from_ratio_growth` proves the exact logical implication from unbounded ratio growth $\forall C, \exists N, C \cdot r_3(N) < r_k(N)$ to `¬ ∃ C, ∀ N, r k N ≤ C * r 3 N`; the analytic growth bound itself is cited from Kelley–Meka (2023) and Rankin (1961).

## 2. Signed-Giuga & `mse-2615963` (`ChebyshevSignedGiuga.lean`)
- **Upstream Pinned File:** `open-math-agents/statements/mse-2615963.lean` (and reductions `R1..R3` ruling out even $r \le 4$).
- **Upstream Statement:** Does there exist a composite squarefree odd integer $n = p_1 \cdots p_r$ ($r \ge 2$) and signs $\epsilon_i \in \{\pm 1\}$ such that for every $i$, $p_i \mid (n/p_i - \epsilon_i)$ and $(p_i - \epsilon_i) \mid (n - 1)$? (Origin: Chebyshev–Lucas trace sum $\sum_{x \in \mathbb{Z}/n\mathbb{Z}} C_n(x) \equiv \pm 1$ / MathStackExchange #2615963.)
- **Our Lean 4.35.0 Structures:**
  - `SignedGiuga` encodes distinct odd primes `ps` with `signs ∈ {1, -1}` and `(p : Int) ∣ ((n / p : Nat) : Int) - s`.
  - `StrongSignedGiuga extends SignedGiuga` adds `((p : Int) - s) ∣ ((n : Int) - 1)` — **exact arithmetic equivalence** to `mse-2615963`.
- **Fidelity Status:** **Exact mathematical equivalence.** `strong_signed_giuga_no_even_le_26` proves unconditionally that no even-$r$ solution exists for $2 \le r \le 26$ (and $2 \le r \le 35$ when $3 \mid n$), strictly subsuming LTS's $r \le 4$ by $6.5\times$.

## 3. Agoh–Giuga $3 \mid n$ Parity & Harmonic Bound (`AgohGiugaParity.lean`)
- **Upstream Pinned File:** `open-math-agents/reductions/AgohGiuga.agoh_giuga.variants.giuga.R2.lean` (`H1` asserts for odd strong Giuga $n$ divisible by 3: `Odd ω(n)`, `37 ≤ ω(n)`, `1 ≤ k`, leaving `k = 1` open).
- **Our Lean 4.35.0 Structure:** `OddStrongGiuga` encodes distinct odd primes `ps` (`2 ≤ ps.length`) with `p ∣ (n/p - 1)` (Giuga) and `(p - 1) ∣ (n/p - 1)` (Carmichael; equivalent to `(p - 1) ∣ (n - 1)` since `n/p - 1` and `n - 1` differ by `(p - 1)(n/p)`!).
- **Fidelity Status:** **Exact equivalence** for odd squarefree strong Giuga numbers (every Giuga number is automatically squarefree since $p^2 \mid n \implies p \mid n/p \implies p \nmid (n/p - 1)$). `agoh_giuga_mod3_kills_k_eq_1` proves `giugaK G % 2 = 0 ∧ 2 ≤ giugaK G` and `agoh_giuga_mod3_omega_ge_4097` proves `4097 ≤ G.ps.length`.

## 4. `Eval-stack/edens-conjecture` Variant 3 (`EdenStrangeSeparation.lean`)
- **Upstream Pinned File:** `Eval-stack/edens-conjecture` (`EmbeddedStrange` Variant 3).
- **Fidelity Scope:** We explicitly affirm that `Eval-stack/edens-conjecture`'s `MainProof` validly refutes Variants 1, 2, and 4. Our module constructs an explicit discrete/rational model of the Cantor comb of irrational-rotation 2-tori proving that any predicate requiring only (i) compact invariant subset, (ii) non-integer Hausdorff/box-type Cantor dimension, and (iii) zero-measure / minimal-fiber dynamics without topological transitivity or sensitive dependence is satisfied by a non-chaotic isometry (`cantorComb_is_isometry`, `cantorComb_not_sensitive`, `cantorComb_not_topologically_transitive`). `doubling_is_sensitive` proves our sensitivity predicate is non-vacuous.

## 5. LTS Verifier Soundness Models (`VerifierSoundness.lean`)
- **Upstream Pinned Files:** `open-math-agents/tools/lint.py` (line 630), `open-math-agents/tools/check.sh`, `wiki.lefttosolve.com/api/frontier`.
- **Fidelity Scope:** Abstract finite-state transition models proving exact soundness/incompleteness properties of the audited regex, dummy split, disproof-gating, and frontier-aggregation logic; paired with live executable patch regression tests in `tests/test_upstream_patches.py` directly on the real Python/Bash scripts.
