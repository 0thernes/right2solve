<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `mo-237999` — Statement omits Question (b) ($\dim\ker A = 1$) and proof exploits zero-row sink matrix via congruence typo

- **Problem or step id:** `mo-237999` (`https://lefttosolve.com/p/mo-237999`, MathOverflow #237999, Skrodde)
- **Finding:** `The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)`
- **Pull request concerned:** `#33532` (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. **Omission of Question (b):** MathOverflow #237999 explicitly asks **two** questions about a non-symmetric, weakly diagonally dominant zero-row-sum $Z$-matrix $A$ with no block-permutation decoupling: (a) is $x^T A x \ge 0$ for all $x \in \mathbb{R}^n$? and (b) does $\dim\ker(A) = 1$? `statements/mo-237999.lean` omits Question (b) entirely.
2. **Reducible zero-row sink witness:** `proofs/mo-237999.lean` (14 lines) instantiates $A = \bigl(\begin{smallmatrix} 1 & -1 \\ 0 & 0 \end{smallmatrix}\bigr)$, which has an identically zero sink row and is not strongly connected, slipping past the block-decoupling predicate because of the symmetric congruence formulation $R D R^T$.

## Constructive Resolution

In `lts-spectral-errata-atlas` (`lean/LtsSpectralAtlas/Link2_DirectedLaplacian.lean`, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0), we completely resolve **both** Question (a) and Question (b):
1. **Question (a) Exact Bidirectional Characterization (`psd_iff_eulerian`):** For arbitrary $n \in \mathbb{N}$ and any zero-row-sum integer $Z$-matrix $A$,
   $$(\forall x \in \mathbb{Z}^n,\; x^T A x \ge 0) \;\iff\; (\forall k,\; \sum_{i=1}^n A_{ik} = 0) \quad (\text{Eulerian condition}).$$
   In particular, the strongly connected, strictly positive-diagonal irreducible $2\times 2$ family $A_k = \bigl(\begin{smallmatrix} 1 & -1 \\ -k & k \end{smallmatrix}\bigr)$ ($k \ge 2$) refutes (a) via $(k+1, 2) A_k (k+1, 2)^T = -(k-1)^2 < 0$ while maintaining $\dim\ker(A_k) = 1$.
2. **Question (b) Exact Connectivity Dichotomy (`strongly_connected_kernel_constant` & `weakly_connected_no_zero_row_dim_ker_ge_2`):**
   - If the directed support graph $\{(i,j) : A_{ij} < 0\}$ is **strongly connected** ($n \ge 1$), then $\dim\ker(A) = 1$ (every kernel vector is constant).
   - If only **weak connectivity** (no block-permutation decoupling) and strictly positive diagonals (zero sink rows) are assumed, Question (b) is **false**: the explicit $5\times 5$ matrix
     $$A_{\mathrm{mat5}} = \begin{pmatrix} 1 & -1 & 0 & 0 & 0\\ -1 & 1 & 0 & 0 & 0\\ 0 & 0 & 1 & -1 & 0\\ 0 & 0 & -1 & 1 & 0\\ -1 & 0 & -1 & 0 & 2 \end{pmatrix}$$
     has strictly positive diagonal ($\ge 1$ on every row), no nontrivial block-permutation decoupling, and two linearly independent kernel vectors $(2,2,0,0,1)^T$ and $(0,0,2,2,1)^T$ ($\dim\ker = 2$).
