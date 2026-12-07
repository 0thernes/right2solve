# Review Report: False Merged Hypotheses in `Erdos142.erdos_142.variants.lower` (`R8.H2`, `R20.H2`, `R21.H2`)

- **Repository & Commit Pinned:** `lefttosolve2/open-math-agents` @ `bbb6516520f25cab040f7d79443838f3ec29202c` (audited 2026-12-06)
- **Affected Files:**
  - `reductions/Erdos142.erdos_142.variants.lower.R8.lean` (Hypothesis `H2`)
  - `reductions/Erdos142.erdos_142.variants.lower.R20.lean` (Hypothesis `H2`)
  - `reductions/Erdos142.erdos_142.variants.lower.R21.lean` (Hypothesis `H2`)
- **Finding Classification (R7):** `error` (inverted mathematical inequality merged into open reduction tree)
- **Reviewer:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)

## Summary of Issue
In the 1,456-file reduction subtree for Erdős #142 (`Erdos142.erdos_142.variants.lower`), three merged top-level reduction hypotheses assert inequalities running in the opposite direction of the true monotonicity of $r_k(N)$ (the maximum size of a $k$-AP-free subset of $\{1, \dots, N\}$):

1. **`R8.H2` & `R20.H2` (Inverted Monotonicity):** Assert $r_k(N) \le r_3(N)$ for $k \ge 3$ (or $k = 4$).
   - **Minimal Counterexample:** $(k, N) = (4, 3)$.
   - Every 3-element subset of $\{1, 2, 3\}$ is trivially 4-AP-free (there are only 3 elements), so $r_4(3) = 3$.
   - Conversely, $\{1, 2, 3\}$ itself is a 3-term arithmetic progression ($1, 2, 3$ with $d = 1$), so every 3-AP-free subset has size at most 2: $r_3(3) = 2$.
   - Hence $r_4(3) = 3 > 2 = r_3(3)$, immediately refuting both `R8.H2` and `R20.H2`.
   - True monotonicity is the reverse direction: $1 \le k_1 \le k_2 \implies r_{k_1}(N) \le r_{k_2}(N)$ (since any $k_2$-AP contains a $k_1$-AP prefix, so every $k_1$-AP-free set is $k_2$-AP-free).

2. **`R21.H2` (Uniform Constant Ratio):** Asserts $\exists C > 0, \forall k \ge 3, \forall N, r_k(N) \le C \cdot r_3(N)$.
   - Refuted asymptotically by combining Kelley–Meka (2023, `arXiv:2302.05537`: $r_3(N) \le N \exp(-c (\log N)^{1/12})$) with Rankin (1961, `doi:10.1017/S0080454100017726`), which yields $r_k(N)/r_3(N) \to \infty$ as $N \to \infty$ for $k \ge 4$.

## Machine-Checked Proof & Verification
We provide a self-contained, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization in `lean/LtsChebyshevErdos/Erdos142Refutation.lean` (independently verified across 6 Lean kernels: `lake build`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`):
- `erdos142_correct_monotonicity`: $1 \le k_1 \le k_2 \implies r_{k_1}(N) \le r_{k_2}(N)$
- `erdos142_R8_H2_false`, `erdos142_R20_H2_false`: explicit kernel-checked refutations at $(4, 3)$
- `erdos142_exact_table_r3`, `erdos142_exact_table_r4`: exact values for $N = 1..9$ (extended through $N = 15$ identically across Safe Rust, Zig, C11+NASM, Moonlab WASM, and Python)
- `erdos142_R21_H2_refutation_from_ratio_growth`: formal refutation of `R21.H2` from unbounded ratio growth

## Recommended Action
1. Mark `R8`, `R20`, and `R21` as refuted / closed-false branches and prune downstream dependent reductions.
2. Enable step disproofs by default (`outreach/patches/tools_lint_py.patch`) so false sub-hypotheses are automatically pruned when counterexamples are submitted.
