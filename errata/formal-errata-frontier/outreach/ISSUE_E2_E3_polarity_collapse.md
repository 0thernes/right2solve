<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Title: Errata (E2, E3): Unconstrained `Prop` fields allow trivial 1-line solutions/refutations of `wpc-hilbert-twelfth-problem` and `wpc-final-state-conjecture`

Hello Left to Solve maintainers (cc `@JosiahMcj`, `@ordinarybob`),

At commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`, two unreviewed `wpc-*` formalizations suffer from dual Curry–Howard polarity collapses where unconstrained `Prop` fields inside `structure` definitions allow proofs to bypass all mathematical content:

## 1. E2 — `wpc-hilbert-twelfth-problem` (Positive Polarity Collapse)
- **Statement:** `statements/wpc-hilbert-twelfth-problem.lean` (SHA-256 `3d360bdae644582020fa291566e27d752dd1e6b2e38ed2c20e63e25f383a2e67`)
- **Proof:** `proofs/wpc-hilbert-twelfth-problem.lean` (229 bytes, SHA-256 `6b979fa36daa727f975af0b12bd72a9261aaf0e115339d7f698639961002faed`)
- **Defect:** `AnalyticGenerator` declares `isAnalyticOnDomain : Prop` and `specialValuesGenerateAllAbelianExtensions : Prop` as data fields of an existentially quantified structure. The 229-byte proof instantiates both fields with `True` and `fun z => z` via `True.intro`.
- **Recommended Repair:** Remove `Prop`-typed semantic obligations from existential `structure` carriers; define external semantic predicates on the carrier type (and pair new statements with a non-vacuity check ensuring `fun z => z` does not satisfy the predicate).

## 2. E3 — `wpc-final-state-conjecture` (Negative Polarity Collapse)
- **Statement:** `statements/wpc-final-state-conjecture.lean` (SHA-256 `b92ca0148c6ed86a167e50a16523eef2abddb5dc7f27533e7adb7182ce2126d3`)
- **Proof:** `proofs/wpc-final-state-conjecture.lean` (311 bytes, SHA-256 `56674277149697f1d96f9d29524143942a508532a6319bd2cb4275b5608a6604`)
- **Defect:** `PhysicalModel` quantifies universally over an unconstrained relation `evolvesTo : Data -> FinalState -> Prop`. The 311-byte disproof instantiates `evolvesTo := fun _ _ => False`, vacuously refuting the conjecture even when unitary/bijective models exist.
- **Recommended Repair:** Require existence/well-posedness axioms (e.g., global PDE solution existence or bijective evolution invariants) directly inside `PhysicalModel`, or mark the statement as blocked pending Mathlib Lorentzian/Einstein PDE infrastructure.

A formalization of this duality and a static `tools/lint.py` rule flagging `: Prop` structure fields (`E2-PROP-FIELD-IN-STRUCTURE` / `E3-UNCONSTRAINED-UNIVERSAL-REL`) is available in `https://github.com/0thernes/lts-formal-errata-frontier`.

Best regards,  
Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
