<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Glossary (`docs/glossary.md`)

- **Degenerate Edge-Case Witness:** A formally valid Lean proof of an existential negation (e.g., `∃ n A, ...`) that satisfies the formal type via a trivial boundary case (`n=1` edgeless graph, `1×1` matrix, `ρ ≡ 1`, `X_2 ≡ X_3 ≡ 0`) while missing the genuine non-degenerate mathematical phenomenon.
- **Eulerian Digraph:** A weighted directed graph (or zero-row-sum $Z$-matrix $A$) whose column sums also vanish ($\sum_i A_{ik} = 0$ for every $k$), i.e., in-degree equals out-degree at every vertex. By Theorem 4.1 (`psd_iff_eulerian`), a zero-row-sum $Z$-matrix is positive semidefinite if and only if it is Eulerian.
- **FNV-1a64 Parity Digest:** Deterministic 64-bit Fowler–Noll–Vo hash computed over the canonical sorted sequence of exact verification outputs across five independent native engines (`70b782493fb2c2c6`).
- **Hurwitz Boundary $H_{\mathrm{Zhang}}(R,u,y)$:** Exact homogeneous quartic polynomial $(3u^2 + R^2)y^2 - u^2(R+u)^2$ separating strictly Hurwitz-stable eigenvalues ($H_{\mathrm{Zhang}} < 0$) from strictly left-half-plane unstable eigenvalues ($H_{\mathrm{Zhang}} > 0$) of Zhang's $2n\times 2n$ block matrix $M(G)$.
- **Palomar Signature Comparator:** Strict verification pattern pairing a standalone challenge file (`lean/PalomarChallenge.lean`, containing `sorry` stubs, excluded from default targets) against a proof file (`lean/PalomarSolution.lean`, zero `sorry`) whose theorem declarations match byte-for-byte.
- **Review-to-Main Golf Drift:** Divergence occurring when a post-review proof-shortening ("golf") pass overwrites a reviewed proof on `main` without invalidating or updating the `confirmed` review record in `content/open_review.json`.
- **Shear-Congruence Orbit Bijection $P_c(u)$:** Invertible lower-triangular matrix $\bigl(\begin{smallmatrix} 1 & 0 \\ cu & I_m \end{smallmatrix}\bigr)$ whose congruence action $P_c B P_c^T$ preserves symmetry and rank while shifting trace linearly by $+2c(u\cdot v)$, yielding exact zero cancellation on the $M_{00}=0, v\ne 0$ stratum over odd finite fields $\mathbb{F}_q$.
- **Zero-`Classical.choice` Core:** A Lean 4 formalization whose `#print axioms` audit contains zero `Classical.choice`, zero `sorryAx`, and zero native-evaluation trust axioms (`[]` or strictly subset of `[propext, Quot.sound]`).
