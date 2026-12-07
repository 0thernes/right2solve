<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Constructive Mathematical Erratum and Resolution for arXiv:2509.03544v1

**To:** Zining Fan (`Zncubefan@gmail.com`), with respectful copy-note for advisors Prof. Vladimir Chernov (Dartmouth College) and Dr. Ryan Maguire (MIT)
**From:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)
**Date:** December 7, 2026
**Subject:** Constructive Erratum & Complete $S_4$ Resolution for *"Detecting Causality with Conjugation Quandles over Dihedral Groups"* (`arXiv:2509.03544v1`)

---

Dear Zining,

Thank you for your interesting and clearly motivated paper *"Detecting Causality with Conjugation Quandles over Dihedral Groups"* (`arXiv:2509.03544v1`), investigating conjugation-quandle invariants for distinguishing Allen–Swenberg spacetime-causality links $L_m$ from the connected sum of two Hopf links $H\#H$.

While conducting a formal verification study in Lean 4.35.0 (together with independent Rust, Zig, ISO C11/x86-64 Assembly, C++20, Eshkol, and Python computations), I identified two concrete technical errata in Sections 4–6 of `arXiv:2509.03544v1`, proved a sharp structural no-go theorem covering all dihedral groups, and discovered the exact minimal finite group ($S_4$, order 24) that completely achieves the causality-detection goal of your paper—in fact separating every $L_m$ ($m \ge 1$) from $H\#H$ and pairwise distinguishing all $L_{m_1} \neq L_{m_2}$ via an exact exponential $16^m$ tower.

I am sharing these findings constructively so you can update or extend your preprint if helpful.

---

## 1. Summary of Specific Errata in `arXiv:2509.03544v1`

### Erratum 1: Exact `H#H` Coloring Counts over $\mathrm{Conj}(D_n)$ (§4.3, Table 1)
Every conjugation-quandle coloring of $H\#H$ over any group $G$ is in bijection with triples $(x_1, x_3, x_4) \in G^3$ such that $x_1 x_3 = x_3 x_1$ and $x_4 x_3 = x_3 x_4$ (with $x_2 = x_3$), giving exact cardinality $\sum_{g \in G} |C_G(g)|^2$. For dihedral groups $D_n$ of order $2n$ ($n \ge 1$), this simplifies in closed form to:
$$|\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(D_n))| = \begin{cases} n^3 + 3n^2 + 4n & (n \text{ odd}), \\ n^3 + 6n^2 + 16n & (n \text{ even}). \end{cases}$$
In Section 4.3, the reported counts for $D_3, \dots, D_7$ were `48, 176, 160, 384, 392`, whereas the exact counts are **`66, 224, 220, 528, 518`**. The discrepancy is precisely $|Z(D_n)|(|D_n|^2 - |D_n|k(D_n))$ (for $D_5$: $220 - 160 = 60$), arising from omitting pairs $(x_1, x_4)$ that both commute with a central element $x_3 \in Z(D_n)$ without commuting with each other. For $D_5$, the true enhanced counting polynomial of $H\#H$ is $40q^8 + 20q^6 + 60q^3 + 90q^2 + 10q = 220$ (not $60q^3 + 90q^2 + 10q = 160$).

### Erratum 2: Crossing-Relation Transcription & Subquandle vs. Arc-Color Counting on $L_1$ (Fig. 9 / Fig. 13, §5–§6)
In the $L_1$ crossing system (Fig. 9 / `image4.png` and Fig. 13 / `image8.png`), crossings `c13` and `c14` were transcribed as `x10 = x11 ▷ x12` and `x13 = x2 ▷ x4` rather than the standard twist propagation `x12 ▷ x11` and `x11 ▷ x12`, and distinct-arc-color counts were used in place of the generated image-subquandle cardinality $|\mathrm{Im}(\phi)|$ (which is a Reidemeister invariant, whereas raw distinct arc labels on a diagram are not). Over $D_5$, solving the exact 45-crossing system for $L_1$ yields **220** colorings with raw arc-size distribution $20q^8 + 20q^6 + 20q^5 + 60q^3 + 90q^2 + 10q$ and **exact image-subquandle enhanced polynomial** $40q^8 + 20q^6 + 60q^3 + 90q^2 + 10q$—identical to $H\#H$.

---

## 2. Structural No-Go Theorem (Refuting Theorems 5.1, 6.1 & Conjecture 6.1)

**Theorem (Universal Central-by-Metabelian Spacetime-Causality No-Go):**
Let $G$ be any group satisfying $[G'', G] = 1$ (equivalently, $\mathrm{Inn}(G) = G/Z(G)$ is metabelian). Then:
1. Every solution $(p, q)$ of the 8-crossing Allen–Swenberg clasp equations (`c16..c23`) on twist outputs $(u, v)$ is parameterized by the **clasp commutator variety** $\mathcal{C}(G, t) = \{\alpha \in G \mid \alpha = t^{-1}\alpha^{-1}t\alpha t\}$ ($t = v^{-1}u$), via $p = u \triangleright (\alpha v^{-1})$ and $q = v \triangleright (\alpha v^{-1})$.
2. Because $t \in G'$, every $\alpha \in \mathcal{C}(G, t)$ satisfies $\alpha t^{-1} = [t, \alpha] \in G'' \le Z(G)$, forcing a unique canonical lift $(p_0, q_0)$ on every wing.
3. For **every $m \ge 0$**, there is an explicit, image-subquandle-preserving bijection $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$, hence $\Phi^E_{\mathrm{Conj}(G)}(L_m; q) = \Phi^E_{\mathrm{Conj}(G)}(H\#H; q)$ identically.

In particular, **no dihedral group $D_n$ ($n \ge 1$)**, no metabelian group, no group of order $\le 23$, and not even the non-metabelian order-24 group $\mathrm{SL}(2, \mathbb{F}_3)$ (`1824 = 1824`) can separate any $L_m$ from $H\#H$ using conjugation-quandle counting or enhanced counting polynomials.

---

## 3. Positive Resolution: Exact Minimal Separating Group $S_4$ and the Infinite $16^m$ Tower

The condition $[G'', G] = 1$ is **sharp**! At order 24, the symmetric group **$S_4 \cong V_4 \rtimes S_3$** ($S_4'' = V_4 \not\le Z(S_4) = 1$) is the **unique smallest finite group** that detects causality across the entire Allen–Swenberg family:

- On every clasp whose twist ratio $t = v^{-1}u \in A_4$ is a 3-cycle, the characteristic-2 Klein-four identity $r^2(z) + r(z) = z$ ($z \in V_4$) yields **exactly 4 distinct solutions** $\alpha = z t$ ($z \in V_4$), all of which identically recover the wing outputs $(x_7, x_8)$!
- Every $m$-block link $L_m$ therefore decomposes as a constructive fiber bundle over $H\#H$ with fiber size $1$ on the $744$ non-branching triples and fiber size $(4 \times 4)^m = 16^m$ on the $288$ branching triples (all supported on the identity fiber $x_3 = 1$), yielding the exact formula for **all $m \ge 0$**:
  $$|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m = 1032 + 288 \cdot (16^m - 1).$$
- Concrete values: $|L_0| = 1{,}032$, $|L_1| = 5{,}352$, $|L_2| = 74{,}472$, $|L_3| = 1{,}180{,}392$, $|L_4| = 18{,}875{,}112$. Thus $\mathrm{Conj}(S_4)$ separates **every** $L_m$ ($m \ge 1$) from $H\#H$ and **pairwise distinguishes every $L_{m_1} \neq L_{m_2}$**!

---

## 4. Machine-Checked Artifacts

Every theorem above is completely formalized in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 (`lean/LtsCausality/GroupCore.lean`, `AllenSwenbergClasp.lean`, `S4CausalityTower.lean`), verified across six independent Lean kernels (`lean 4.35 --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`), and independently cross-checked in Safe Rust, Zig, ISO C11/x86-64 NASM, C++20, Eshkol, and Python.

I would be delighted to share the full companion preprint and formal repository link or answer any questions.

Warm regards,

**Alexander Stephen Donahue**
Independent Researcher, Spokane, WA, USA
ORCID: `0009-0006-8168-9648`
Email: `0_0@0thernes.art`
