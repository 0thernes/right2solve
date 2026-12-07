<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Title: Erratum (E1): `Fin.instLT` typeclass shadowing invalidates `opg-order-invariant-queries` statement & disproof (with constructive `tw = 0` repair)

Hello Left to Solve maintainers,

While conducting a specification-fidelity audit of `lefttosolve2/open-math-agents` at commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`, we identified a Lean 4 typeclass-shadowing defect in `statements/opg-order-invariant-queries.lean` that renders `proofs/opg-order-invariant-queries.lean` vacuous.

## Exact Location & Mechanism
- **Statement:** `statements/opg-order-invariant-queries.lean` (line 38, SHA-256 `e85d790ba87219821e2ea67babcb8019eb7e391620fac6fd4dcff3d67746e0d2`)
- **Proof:** `proofs/opg-order-invariant-queries.lean` (SHA-256 `031aa5c9063259c72022226ff19e7afd17c6a571e201d2213cdeaf3b693a457d`)

Line 38 interprets the order relation `.less` on `Fin n` as:
```lean
| .less, xs => letI := order; xs 0 < xs 1
```
Because `Fin n` already carries the global `LT (Fin n)` instance `Fin.instLT`, Lean's typeclass resolution ignores the local `letI := order` and always evaluates standard `<` on `Fin n`. As a result:
1. Every sentence in `OrderedGraphLanguage` trivially satisfies `IsOrderInvariant` by `rfl`.
2. `proofs/opg-order-invariant-queries.lean` exploits the non-order-invariant sentence `∃ x y, x < y ∧ color₀(x)` on `Fin 2` (`k = 0`) to claim a disproof.

## Suggested 1-Line Statement Fix
Replace `letI := order; xs 0 < xs 1` with explicit invocation of the passed order relation:
```lean
| .less, xs => @LT.lt _ order.toLT (xs 0) (xs 1)
```
(or pass `order.lt (xs 0) (xs 1)` directly without typeclass synthesis).

## Constructive Repair Note
Under the repaired unshadowed semantics, LTS's `phi` is demonstrably **not** order-invariant (flipping between ascending and descending orders on `Fin 2`), and the `k = 0` (treewidth-0 / edgeless) case is actually **true** for all color counts `c`, quantifier ranks `q`, and finite linear orders `ord`. We have formalized both the exact bug reproduction and a zero-Mathlib, zero-`Classical.choice`, 6-kernel-verified constructive Ehrenfeucht–Fraïssé collapse proof (`LTSFormalErrata.OrderInvariantRepair.order_invariant_fo_collapse_tw0`) in `https://github.com/0thernes/lts-formal-errata-frontier`.

Best regards,  
Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
