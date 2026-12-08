### Problem or step id

wpc-hilbert-twelfth-problem

### Finding

The formal statement does not say what the problem says (mis-stated, vacuous, degenerate case, typo)

### Pull request concerned (if any)

#171287

### Evidence

**Erratum E16 (`F13`) — Unconstrained Phantom-`Prop` Structure Collapse on Hilbert's 12th Problem (`162` pending pts, #1 highest-point pending entry on `lefttosolve.com`)**

At commit `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`, `statements/wpc-hilbert-twelfth-problem.lean` (SHA-256 `3d360bdae644582020fa291566e27d752dd1e6b2e38ed2c20e63e25f383a2e67`) declares:
```lean
structure AnalyticGenerator (K : Type u) [Field K] where
  f : ℂ → ℂ
  isAnalyticOnDomain : Prop
  specialValuesGenerateAllAbelianExtensions : Prop

theorem main :
    ∀ (K : Type u) [Field K] (_ : NumberField K),
      ∃ f : AnalyticGenerator K,
        f.isAnalyticOnDomain ∧ f.specialValuesGenerateAllAbelianExtensions
```
Because `isAnalyticOnDomain : Prop` and `specialValuesGenerateAllAbelianExtensions : Prop` are unconstrained `Prop` fields inside the existentially quantified structure, `proofs/wpc-hilbert-twelfth-problem.lean` (6 lines, `#171287`, `@AndrewG179`, SHA-256 `6b979fa36daa727f975af0b12bd72a9261aaf0e115339d7f698639961002faed`) "solves" Hilbert's 12th Problem (Kronecker's Jugendtraum) in one line:
```lean
exact ⟨⟨fun z => z, True, True⟩, True.intro, True.intro⟩
```

In `LtsErrata.GrandConjectureVacuityCollapses` (zero-Mathlib Lean 4.35.0, **zero axioms `[]`**), we prove both `existential_phantom_prop_always_provable` and `existential_phantom_prop_negation_also_provable`: any existential record carrying unconstrained `Prop` fields satisfies BOTH `r.propA ∧ r.propB` AND `¬ r.propA ∧ ¬ r.propB` identically, carrying zero mathematical content.

Notice also that lines 24–26 of `statements/wpc-hilbert-twelfth-problem.lean` document that this same unconstrained `Prop`-field structure pattern was replicated across multiple other statements (`wp-zilber-pink-conjecture`, `mo-345680`, ..., `mo-64146`), which should be audited and flagged together.

Repository & zero-axiom formal proofs:
`https://github.com/0thernes/right2solve/tree/main/research/forensic-errata-frontier`

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
