### Problem or step id

wp-first-order-theories

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

#222826

### Evidence

**Erratum E18 (`F15`) — Missing `0 < card` Positivity / Uncountability Guard (`card = 0` Collapse, `96` pending pts)**

At commit `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`, `statements/wp-first-order-theories.lean` (SHA-256 `154b91886d2bb72fd0940b76c2ee93c0d6fcf4124e57dbd85f5d4727250cef9a`) quantifies Shelah's uncountable main-gap statement over an unconstrained cardinal parameter `card` without requiring `0 < card` (or uncountability $\aleph_1 \le \kappa$).

As a result, `proofs/wp-first-order-theories.lean` (13 lines, `#222826`, `@wqty123`, adapted from `@xor2k` `#192158`, SHA-256 `536895dc8878332cfaf96aa18da7a0efc50c632521039a62a337384c4521a40f`) "disproves" Shelah's Main Gap conjecture solely by instantiating `card = 0` on the empty signature `σ := ⟨fun _ => ∅, fun _ => ∅⟩`, immediately deriving `Cardinal.mk ∅ < 0` (`not_lt_of_ge zero_le`).

In `LtsErrata.GrandConjectureVacuityCollapses.zero_cardinal_lower_bound_collapse` (zero-Mathlib Lean 4.35.0, **zero axioms `[]`**), we formalize this degenerate boundary collapse and the minimal positivity fix (`0 < κ`).

Repository & zero-axiom formal proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
