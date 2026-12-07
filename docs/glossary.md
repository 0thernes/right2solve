# Glossary (`docs/glossary.md`)

- **Allen–Swenberg Links ($L_m$):** Infinite family of 2-component links sharing the Alexander, Jones, and HOMFLY-PT polynomials of $H\#H$ ($L_0$), modeling spacetime causal relatedness in $(2+1)$-D globally hyperbolic spacetimes.
- **Central-by-Metabelian Group:** A group $G$ satisfying $[G'', G] = 1$ (equivalently $\mathrm{Inn}(G) = G/Z(G)$ metabelian); strictly larger than metabelian groups and includes $\mathrm{SL}(2,\mathbb{F}_3)$.
- **Clasp Commutator Variety ($\mathcal{C}(G, t)$):** $\{\alpha \in G : \alpha = t^{-1}\alpha^{-1} t \alpha t\}$, parametrizing all solutions of the 8-crossing Allen–Swenberg clasp core equations.
- **Conjugation Quandle ($\mathrm{Conj}(G)$):** Group $G$ equipped with $x \triangleright y := y^{-1} x y$ and $x \triangleright^{-1} y := y x y^{-1}$.
- **ORMEC Composite:** Entity-blind weighted index combining `ASOI`, `FVTAI`, `RSEI`, and `RCTI` over admissible integer weight simplex vectors (`lean/Right2SolveScoring/`).
- **Offset vs. Principal-Value Logarithmic Integral:** $\mathrm{Li}(x) = \int_2^x dt/\ln t$ vanishes at $x=2$ (causing PR `#213545` to collapse Skewes's number to `2`), whereas $\mathrm{li}(x) = \mathrm{p.v.}\int_0^x dt/\ln t = \mathrm{li}(2) + \mathrm{Li}(x)$ with $\mathrm{li}(2) \approx 1.04516378 > 1$.
- **Rule R7 10-Class Taxonomy:** Strictly single-class defect labels (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) defined in `.github/labels.tsv`.
- **Six-Kernel Verification:** Independent replay of the same Lean 4.35.0 proof terms across `lean --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` (hard-error axiom gate strictly on `[propext, Quot.sound]`).
