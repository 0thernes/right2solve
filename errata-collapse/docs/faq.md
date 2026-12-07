<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Frequently Asked Questions

**Q: Does this project claim to solve Hilbert's 12th Problem, the Final State Conjecture, Bost, Manin, or Conway's Holyhedron problem?**
No. Errata E1--E5 prove that the *merged LeftToSolve statements* for those five problems contain formalization defects (vacuous `Prop` fields, unconstrained models, omitted separation/homotopy axioms, missing `n >= 2` guard, or operator-precedence typos) so the merged LTS proofs do not settle the genuine conjectures.

**Q: What positive theorem IS proved in Lean 4.35.0?**
We prove the full constructive **Order-Invariant First-Order Collapse Theorem** on treewidth-0 finite colored graphs (`order_invariant_collapse_tw0`), for all color counts `c`, all quantifier ranks `q`, all finite sizes `m`, and all strict linear orders, complete with an executable normal-form compiler `compileToUnordered` — directly inverting LTS's false disproof in `opg-order-invariant-queries` (Erratum E6).

**Q: Why are security/checker bugs omitted from the public paper?**
Per `lefttosolve2/open-math-agents/SECURITY.md`, verifier soundness defects are handled strictly via private responsible disclosure prior to patching.
