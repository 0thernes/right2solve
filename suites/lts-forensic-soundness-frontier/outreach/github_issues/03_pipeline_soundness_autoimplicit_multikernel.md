<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Soundness Hardening Proposal: `autoImplicit`, `Or.inr` Disjunction Guard, & Multi-Kernel Checks

**Audited commit:** `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319` (2026-12-06)
**Companion Patch:** `patches/01_oma_tools_check_multikernel_no_autoimplicit.patch`
**Formal Proof Witness:** `lean/LtsFrontier/SoundnessMetatheory.lean` (`palomar_1_four_soundness_obstructions`)

## Context
Our commit-pinned audit of OMA (including `open_review.json` showing `6,736 / 9,835 = 68.49%` non-confirmed statements: `4,569` known, `2,167` flagged, `3,099` confirmed open) identified four recurring extra-kernel verification failure modes:
1. **Implicit quantification (`autoImplicit = true`):** Typographical undeclared identifiers become universally quantified free variables, allowing vacuous proofs.
2. **Unchecked `Or.inr` disjunction wrappers (`P \/ ~P`):** When a statement weakens the original mathematical hypothesis (as in `mo-474314`, encoding `delta >= 7` instead of `kappa >= 7`), closing `Or.inr` automatically marks the headline problem solved while leaving the true conjecture open.
3. **Single-kernel reliance & missing axiom audit:** Without verifying `#print axioms` against an allowlist and running an independent checker (`leanchecker --fresh` or `con-leche`/`nanoda_bin`), `native_decide`, custom axioms, or elaboration edge cases can slip through.
4. **Zenodo / `HEAD` drift:** Cross-referencing DataCite Zenodo (`1,146` LeftToSolve DOIs) shows dozens of Zenodo records pointing to proofs subsequently removed or renamed in `HEAD`.

## Constructive Patch Included
See `patches/01_oma_tools_check_multikernel_no_autoimplicit.patch`, which provides a drop-in verification check script enforcing:
- `set_option autoImplicit false` & `set_option relaxedAutoImplicit false`,
- strict ban on `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, and custom `axiom`,
- explicit human-review flagging whenever an `Or.inr` branch closes a disjunctive problem statement,
- independent verification with `leanchecker --fresh`.
