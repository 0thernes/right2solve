<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Review Report (E5): `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron`

- **Problem slug:** `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron`
- **Suggested review verdict:** `flagged` (statement-fidelity defect)
- **Target commit:** `c9fb3b6d83a450096f4325113516a49ad83bf59a` (2026-12-06)
- **Current status at snapshot:** `open_review`: `unreviewed`, `community_review`: `unreviewed`, live wiki: `{'closed': True, 'open': 0, 'solved': 1}`
- **Attributed credit:** @geoffreybyers (statement), @grigiq (proof)
- **Pinned artifact hashes (SHA-256):**
  - `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean` (138 lines): `4faa674351a9d67a2009ae36ee2c60e1856abed067677d12aeaf0691ed663024`
  - `proofs/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean` (52 lines): `443821296e3c7a0bc232079cd343cc30ca5502328a0e2576502e45822b1ae55c`
  - Live wiki JSON (`https://wiki.lefttosolve.com/problem/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron`): `9dfe79dd6331d0b8e18ced3d4d71ac6913ccbe1c8d733aa049ef4ad75a94467f`

## Summary of Statement-Fidelity Defect

In `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean`, the polygon non-adjacent-edge disjointness guard writes `j + 1 % n ≠ i`, which Lean 4 parses as `j + (1 % n) ≠ i` because `%` binds tighter than `+`. For every `n ≥ 3`, setting `i = 0` and `j = n - 1` satisfies `j + (1 % n) = n ≠ 0 = i`, forcing adjacent wrap-around edges `(0, n - 1)` to be disjoint despite sharing vertex `v 0`. `proofs/...-holyhedron.lean` therefore proves `∀ P, False` (no holyhedron exists), contradicting Vinson (2000).

## Recommended Remediation

Flag `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron` in `content/open_review.json` (`verdict: flagged`) and repair the parenthesization to `(j + 1) % n ≠ i` (plus verify non-vacuity with a triangle/square witness).

## Independent Formal Verification

Zero-Mathlib Lean 4.35.0 audit theorem `e5_holyhedron_precedence_and_repair` (6 kernels, proving `BuggyPolygon n` empty for all `n` and constructing explicit `n = 3` and `n = 4` exact-integer witnesses under the repaired spec).

Respectfully submitted for maintainer and author review by Alexander Stephen Donahue
(ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
