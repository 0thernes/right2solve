### Problem or step id

wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

#222823

### Evidence

**Erratum E19 (`F16`) — Omitted `1 ≤ n` Domain Guard (`n = 0` Discrete 0-Manifold Collapse on Smooth Generalized Poincaré Conjecture, `96` pending pts)**

At commit `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`, `statements/wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true.lean` (SHA-256 `5b8b4d940d50c1c3cad4892d4451dea9fd63ad9c4714e604eb4075999b31a08c`) states:
```lean
theorem main :
    {n : ℕ | DifferentialPoincareConjecture n} = {1, 2, 3, 5, 6, 12, 56, 61} ∨
    {n : ℕ | DifferentialPoincareConjecture n} = {1, 2, 3, 4, 5, 6, 12, 56, 61}
```
Because `n : ℕ` starts at `0` (not `1`), `proofs/wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true.lean` (46 lines, `#222823`, `@wqty123`, adapted from `@xor2k` `#185994`, SHA-256 `f9d8aae3d977fe8ac31cb0513b4ea20fd513eef62bc2101bbe72f0d3fa1979a7`) "disproves" the Smooth Generalized Poincaré Conjecture solely by showing `DifferentialPoincareConjecture 0` holds (every homotopy equivalence between discrete 0-manifolds is a bijection, hence a diffeomorphism!) and `0 ∉ {1, 2, 3, ...}`—leaving dimension 4 and all dimensions `n ≥ 64` completely untouched.

In `LtsErrata.GrandConjectureVacuityCollapses` (`dpc_holds_at_dimension_zero`, `zero_dimension_refutes_unrestricted_disjunction`, **zero axioms `[]`**), we formalize this zero-dimension boundary collapse and recommend restricting the set to `{n : ℕ | 1 ≤ n ∧ DifferentialPoincareConjecture n}`.

Repository & zero-axiom formal proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
