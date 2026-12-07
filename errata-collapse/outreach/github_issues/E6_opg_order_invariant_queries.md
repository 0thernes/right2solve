<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Review Report (E6): `opg-order-invariant-queries`

- **Problem slug:** `opg-order-invariant-queries`
- **Suggested review verdict:** `flagged` (statement-fidelity defect)
- **Target commit:** `c9fb3b6d83a450096f4325113516a49ad83bf59a` (2026-12-06)
- **Current status at snapshot:** `open_review`: `unreviewed`, `community_review`: `unreviewed`, live wiki: `{'closed': True, 'open': 0, 'solved': 1}`
- **Attributed credit:** upstream-statement (statement)
- **Pinned artifact hashes (SHA-256):**
  - `statements/opg-order-invariant-queries.lean` (78 lines): `e85d790ba87219821e2ea67babcb8019eb7e391620fac6fd4dcff3d67746e0d2`
  - `proofs/opg-order-invariant-queries.lean` (126 lines): `031aa5c9063259c72022226ff19e7afd17c6a571e201d2213cdeaf3b693a457d`
  - Live wiki JSON (`https://wiki.lefttosolve.com/problem/opg-order-invariant-queries`): `465612c58fcddd669049dace0b05ac7bfa947c368ae014e024ef1356df4de9e5`

## Summary of Statement-Fidelity Defect

In `statements/opg-order-invariant-queries.lean` line 45, `.less` is interpreted as `| .less, xs => letI := order; xs 0 < xs 1`. Because `order : LinearOrder (Fin n)` provides `LT (Fin n)` only indirectly via `Preorder.toLT`, Lean 4 resolves `<` via the direct global `Fin.instLT`, ignoring `order` completely! Consequently `proofs/opg-order-invariant-queries.lean` proves `IsOrderInvariant phi` for `φ := ∃ x y, x < y ∧ color 0 x` by `rfl` (lines 16-18) and falsely 'disproves' Benedikt-Segoufin (2009) on treewidth `k = 0`.

## Recommended Remediation

Flag `opg-order-invariant-queries` in `content/open_review.json` (`verdict: flagged`), replace `letI := order; xs 0 < xs 1` on line 45 with explicit `@LT.lt _ order.toLT (xs 0) (xs 1)` (or `order.lt (xs 0) (xs 1)`), and remove the invalid disproof. On the repaired semantics, the treewidth `k = 0` theorem is TRUE and we have formally proved it constructively in Lean 4.35.0!

## Independent Formal Verification

Zero-Mathlib Lean 4.35.0 theorems `e6_lean4_letI_shadowing_demo`, `e6_phiLTS_not_order_invariant`, and the full positive `order_invariant_collapse_tw0` theorem (all 6 kernels accepted).

Respectfully submitted for maintainer and author review by Alexander Stephen Donahue
(ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`).
