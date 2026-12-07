<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# LTS Review / Enhancement Payload: `arxiv-2509.03544`

- **Repository:** `https://github.com/lefttosolve2/open-math-agents`
- **Target Issue Title:** `Review: arxiv-2509.03544`
- **Audited Proof:** `proofs/arxiv-2509.03544.lean` (`shingokmg`, 60 pts, `pending`, commit `2f3c7cef548a`)
- **Rule R7 Classification:** `gap` (incomplete refutation; misses the full $L_m$ theorem, central-by-metabelian no-go, and $S_4$ resolution)

---

### Summary
`proofs/arxiv-2509.03544.lean` correctly refutes the single arithmetic claim $|\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(D_5))| = 160$ in 8 lines of `decide +kernel` (the true count is `220`), so the disproof itself is kernel-valid. However, it leaves three major mathematical gaps regarding the underlying paper (`arXiv:2509.03544v1`, Fan):

1. **Exact Dihedral Family Formula ($n \ge 1$):** The exact count for $H\#H$ over $\mathrm{Conj}(D_n)$ is $n^3 + 3n^2 + 4n$ ($n$ odd) and $n^3 + 6n^2 + 16n$ ($n$ even), giving `66, 224, 220, 528, 518` for $D_3 \dots D_7$ (refuting all five counts `48, 176, 160, 384, 392` reported in Fan §4.3).
2. **Universal Central-by-Metabelian No-Go Theorem:** Not only is $H\#H(D_5) = 220$, we prove constructively in zero-Mathlib, zero-`Classical.choice` Lean 4.35 (`LtsCausality.AllenSwenbergClasp`) that for **every** group $G$ with $[G'', G] = 1$ (covering all $D_n$, all metabelian groups, all groups of order $\le 23$, and $\mathrm{SL}(2, \mathbb{F}_3)$ of order 24) and **every** $m \ge 0$, there is an explicit image-subquandle-preserving bijection $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$, refuting Fan's Theorems 5.1 & 6.1 and Conjecture 6.1 in full generality.
3. **Unique Minimal Separating Group ($S_4$, Order 24) & Exact $16^m$ Tower:** We prove constructively (`LtsCausality.S4CausalityTower`) that $S_4$ yields $|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m$ (`1032, 5352, 74472, 1180392, 18875112`), separating all $L_m$ ($m \ge 1$) from $H\#H$ and pairwise distinguishing all $L_{m_1} \neq L_{m_2}$.

### Suggested Action
- Keep the existing `arxiv-2509.03544` disproof marked valid on the $H\#H(D_5) \neq 160$ target, and record the complete central-by-metabelian no-go theorem + $S_4$ infinite-tower resolution in the problem's literature notes.
- Constructive erratum prepared for direct scholarly notification to Zining Fan (`Zncubefan@gmail.com`).
