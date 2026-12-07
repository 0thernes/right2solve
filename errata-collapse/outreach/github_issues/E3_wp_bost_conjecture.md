<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Review Report (E3): `wp-bost-conjecture`

- **Problem slug:** `wp-bost-conjecture`
- **Suggested review verdict:** `flagged` (statement-fidelity defect)
- **Target commit:** `c9fb3b6d83a450096f4325113516a49ad83bf59a` (2026-12-06)
- **Current status at snapshot:** `open_review`: `unreviewed`, `community_review`: `unreviewed`, live wiki: `{'closed': True, 'open': 0, 'solved': 1}`
- **Attributed credit:** @Tister (statement)
- **Pinned artifact hashes (SHA-256):**
  - `statements/wp-bost-conjecture.lean` (148 lines): `485dd5fdbeb0c989cc10b128d9378c38bb1e07ae10a2f8fd22036d4f115353bb`
  - `proofs/wp-bost-conjecture.lean` (115 lines): `7ed8b08014552119834932d649e1384c3f40e380bc5d82c194081d9787f5fd17`
  - Live wiki JSON (`https://wiki.lefttosolve.com/problem/wp-bost-conjecture`): `bdda8ca5d71941a03a95a57edbbab674bc60aff570e2eb79071da6b5b17aeae5`

## Summary of Statement-Fidelity Defect

In `statements/wp-bost-conjecture.lean`, `IsModelForFiniteSubgroups` omits Hausdorff (`T2Space`) and CW-complex separation axioms, and `BostContext` omits homotopy invariance of the LHS homology functor. `proofs/wp-bost-conjecture.lean` exploits this using `G = PUnit`, the 2-point indiscrete space `TwoPt` (`TopologicalSpace := ⊤`, trivially contractible but non-T2), and the non-homotopy-invariant functor `Finsupp X ℤ` (`ℤ² ≄ ℤ`).

## Recommended Remediation

Flag `wp-bost-conjecture` in `content/open_review.json` (`verdict: flagged`), add `T2Space` / G-CW-complex requirements to `IsModelForFiniteSubgroups`, and require homotopy invariance on the LHS functor in `BostContext`.

## Independent Formal Verification

Zero-Mathlib Lean 4.35.0 audit theorem `LTSErrataCollapse.E3.e3_bost_indiscrete_degeneracy` (axioms: `[propext, Quot.sound]`, accepted by all 6 Lean 4.35.0 kernels).

Respectfully submitted for maintainer and author review by Alexander Stephen Donahue
(ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
