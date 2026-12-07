<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Glossary (`docs/glossary.md`)

- **Anticanonical Height ($H_{-K}$):** For a smooth hypersurface of degree $d$ in $\mathbb{P}^n$, the anticanonical bundle is $\mathcal{O}(n + 1 - d)$; on $\mathbb{P}^1 \subset \mathbb{P}^2$ ($n=2, d=1$), $H_{-K}([a:b]) = \max(|a|, |b|)^2$.
- **Curry–Howard Polarity Collapse:** Specification failure where an unconstrained `Prop` field inside a structure is placed under existential polarity (trivially instantiated with `True`, as in `E2`) or universal polarity (trivially refuted with `fun _ _ => False`, as in `E3`).
- **Ehrenfeucht–Fraïssé (EF) Back-and-Forth Game:** Two-player pebble game characterizing elementary equivalence of first-order structures up to quantifier rank $q$; used constructively in Link 1 with threshold $T(q) = 2^{q+1} - 1$.
- **Eisenstein Integers ($\mathbb{Z}[\omega]$):** The cyclotomic integer ring $\mathbb{Z}[e^{2\pi i/3}]$ satisfying $\omega^2 + \omega + 1 = 0$, used in Link 7 for exact rational-free verification of the Hesse qutrit SIC-POVM.
- **Holyhedron:** A finite three-dimensional polyhedron every face of which contains at least one polygonal hole (introduced by Conway; proved to exist by Vinson 2000).
- **Order-Invariant First-Order Query:** A sentence in $\mathrm{FO}(<, P_0, \dots, P_{c-1})$ whose truth value on a finite structure is independent of the choice of auxiliary linear order $<$.
- **Palomar Comparator:** Lean 4.35.0 `module`-system challenge/solution verification workflow (`PalomarChallenge.lean` vs `PalomarSolution.lean`) checking exact signature match and permitted axioms across independent kernels.
- **SIC-POVM:** Symmetric Informationally Complete Positive Operator-Valued Measure: $d^2$ pure unit rays $|\psi_i\rangle \in \mathbb{C}^d$ satisfying $|\langle\psi_i|\psi_j\rangle|^2 = 1/(d+1)$ for all $i \ne j$ and $\frac{1}{d}\sum_i |\psi_i\rangle\langle\psi_i| = I_d$.
- **Typeclass Shadowing (`Fin.instLT`):** Lean 4 instance resolution choosing a global instance (`Fin.instLT`) over a local `letI` binding on the same type, causing `E1`.
