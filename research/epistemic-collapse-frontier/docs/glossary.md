# Mathematical Disproof & Audit Glossary (`docs/glossary.md`)

## A. Build Standard v1.2.0 Rule R7 Finding Classes (10 Canonical Terms)
- **bug:** Implementation defect in code, script, patch, or proof engineering.
- **error:** Verified runtime, compiler, kernel, arithmetic, or published mathematical error.
- **issue:** Tracked operational, workflow, or documentation deficiency.
- **problem:** Structural mathematical or governance defect requiring redesign.
- **concern:** Audit observation requiring explicit disclosure or trust-boundary note.
- **dilemma:** Competing architectural or policy constraint without a free lunch.
- **conflict:** Disagreement between two files, manifests, counts, or specifications.
- **gap:** Missing artifact, proof link, or verification test coverage.
- **hole:** Exploitable loophole, specification asymmetry, or bypass vector.
- **blindspot:** Unchecked assumption or silent failure mode invisible to existing checks.

## B. 37-Term Mathematical Disproof & Refutation Taxonomy (Integrated with `Right2Solve`)
1. **Counterexample** — concrete instance satisfying all hypotheses while falsifying the conclusion.
2. **Disproof** — complete deductive proof of the negation of a claimed theorem.
3. **Refutation** — formal or constructive invalidation of an erroneous statement or proof.
4. **Falsification** — exhibition of an empirical or formal test outcome contradicting a claim.
5. **Rebuttal** — structured technical response dismantling a claimed argument.
6. **Reductio ad absurdum** — derivation of `False` from the assumed claim.
7. **Proof by contradiction** — showing the claim implies two mutually exclusive propositions.
8. **Proof of impossibility** — demonstrating no object with the required properties can exist.
9. **Obstruction** — algebraic, topological, or combinatorial invariant blocking existence.
10. **No-go theorem** — general impossibility theorem over an entire class of mechanisms.
11. **Non-existence proof** — proof that a purported witness set is empty.
12. **Erratum** — formal correction of an error in a published paper or statement.
13. **Corrigendum** — author-originated or constructive repair fixing an erratum (`Link 4`).
14. **Retraction** — full withdrawal of an unrepairable claim.
15. **Defect** — localized logical or formalization flaw breaking soundness.
16. **Flaw** — broken inferential step invalidating a proof even if the statement holds.
17. **Fallacy** — invalid reasoning pattern (e.g., conflating `Prop` existence with constructive method).
18. **Circular reasoning** — implicitly assuming the target statement or an equivalent hypothesis.
19. **Non sequitur** — conclusion not logically entailed by stated premises.
20. **Gap (in proof)** — unproved intermediate step missing justification.
21. **Oversight** — neglected case, boundary index, or hypothesis (`regular` omitted on RHS in `ERR-01`).
22. **Invalidation** — rendering a claimed badge, score, or certificate epistemically void.
23. **Inconsistency** — coexistence of `P` and `¬P` within an axiom/specification system.
24. **Unsoundness** — acceptance of false statements by a checker or formalization gate.
25. **Vacuity** — theorem whose hypotheses are unsatisfiable, making it trivially true.
26. **Trivialization** — weak formalization collapsing an open problem into a known or easy statement.
27. **Goalpost substitution** — replacing an open exact-constant problem (`K*`) with known loose bounds (`ERR-03`).
28. **Formalization mismatch** — divergence between the prose theorem and its Lean type signature.
29. **Specification gaming** — exploiting syntactic/semantic loopholes to score points without solving the math.
30. **Proof-irrelevance erasure** — Lean `Prop` collapsing distinct algorithmic/constructive methods (`ERR-02`).
31. **Lexical desynchronization** — divergence between a regex/lexer linter (`tools/lint.py`) and the Lean parser (`ERR-07`).
32. **Asymmetry loophole** — applying a regularity guard to one side of an equivalence only (`ERR-01`).
33. **Boundary pathology** — failure occurring cleanly at edge indices or boundary regimes (`2N + 1 < i` in `ERR-04`).
34. **Veto deadlock** — governance rule allowing a single objector to block arbitrarily large consensus (`ERR-05`).
35. **Sybil capture** — vulnerability of identity-gated voting to low-cost account multiplication (`ERR-06`).
36. **Axiom smuggling** — introducing unsound or unintended axioms (`Classical.choice`, `sorryAx`, custom axioms).
37. **Epistemic collapse** — systemic breakdown in which leaderboard points no longer correlate with genuine open-problem resolution.
