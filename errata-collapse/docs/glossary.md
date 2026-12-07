<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Glossary

- **Statement-Fidelity Collapse:** A formal proof that passes a proof assistant's kernel cleanly while proving a statement that materially differs from (or is vacuously weaker/stronger than) the intended mathematical conjecture.
- **Compound-Class `letI` Shadowing:** In Lean 4, introducing a local `LinearOrder (Fin n)` via `letI` does not override global `Fin.instLT` when elaborating `<`, because `Fin.instLT` is a direct instance whereas `LinearOrder.toLT` is an indirect parent projection.
- **Order-Invariant First-Order Sentence:** A sentence in first-order logic with a linear order symbol `<` whose truth value on any finite structure is invariant across all strict linear orders on the domain.
- **Threshold Equivalence (`threshEq T a b`):** `min a T = min b T`, capturing the exact Ehrenfeucht--Fraisse indistinguishability bound `T = 2^q - 1` for `q`-round games on linear orders.
- **Palomar Rules:** Verification standards requiring `module` headers on all Lean files, `<= 10,000` lines per file, `Challenge.lean <= 1,000` lines / `100 KiB`, and multi-kernel replay via `lake comparator --paranoid`.
