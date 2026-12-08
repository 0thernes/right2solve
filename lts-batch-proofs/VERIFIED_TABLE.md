# LeftToSolve Formalization Engine — Verified Running Table (`@0thernes`)

- **Author / Handle:** Alexander Stephen Donahue (`@0thernes`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
- **Toolchain:** `leanprover/lean4:v4.33.1` + `google-deepmind/formal-conjectures@9097e2f90e66`
- **Verified Passing Proofs:** `10/10` total (`294` nominal Scoring v2 points) — **`8` fresh non-colliding `[batch]` PR candidates (`233` Scoring v2 points)** absent from both live `/api/solved` and `open-math-agents` `HEAD` `proofs/`, plus `2` independent verified alternative proofs (`mo-514052`, `mo-298479`; excluded from `[batch]` PR because upstream `main` already merged files despite live API lag).
- **Live On-Site Credit (`lefttosolve.com/a/0thernes`):** `0` (staged locally only; zero unauthorized external PRs submitted).
- **Verification Gates:** Upstream `tools/lint.py` (`ok=true`), exact root-namespace statement guard (`example : type_of% @_root_.<decl> := _root_.OMA.<solution|disproof>`), verbatim `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `native_decide`).

## Running Proof Ledger (Rule 6)

| Problem ID | Statement Match | Polarity | Pts | Batch PR Ready | File Path | `lint.py` | Compiles + Guard | Axioms Used |
|---|---|---|---:|---|---|---|---|---|
| `mo-435725` | yes | `proof` | 31 | **yes** | `proofs/mo-435725.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mse-122690` | yes | `proof` | 28 | **yes** | `proofs/mse-122690.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mse-2271294` | yes | `proof` | 28 | **yes** | `proofs/mse-2271294.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mse-3626640` | yes | `proof` | 29 | **yes** | `proofs/mse-3626640.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mse-4781908` | yes | `proof` | 28 | **yes** | `proofs/mse-4781908.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mse-4782732` | yes | `proof` | 27 | **yes** | `proofs/mse-4782732.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mo-298479` | yes | `disproof` | 30 | no (on upstream main) | `proofs/mo-298479.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mo-514052` | yes | `proof` | 31 | no (on upstream main) | `proofs/mo-514052.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mo-506150` | yes | `proof` | 31 | **yes** | `proofs/mo-506150.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |
| `mo-265088` | yes | `disproof` | 31 | **yes** | `proofs/mo-265088.lean` | yes | yes | `[propext, Classical.choice, Quot.sound]` |

## Literature Citations & Adversarial Self-Checks (Rules 4–5)

### `mo-435725` (31 pts)
- **Literature source:** Held & Karp (1970/1971); Jonker & Volgenant (1982) reduced-cost edge elimination
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mo_435725.main`); root-namespace guard checked; non-vacuous (e.g. symmetric 3-vertex tour with potentials p=0, D_uv > U); zero `native_decide`, zero `sorry`, standard Mathlib axioms only.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mse-122690` (28 pts)
- **Literature source:** Standard complexity-theory closure of NP cap coNP under symmetric difference (MSE 122690)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mse_122690.main`); full bidirectional `↔` across all 4 `(L x, M x)` truth assignments and both `answer : Bool` branches, exact polynomial bound `P + Q + C 2`; zero `native_decide`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mse-2271294` (28 pts)
- **Literature source:** Classical symmetric TSP tour-reversal precedence reduction (MSE 2271294)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mse_2271294.main`); preserves full multiset (`ys.Perm xs`), proves exact cost invariance under `xs.reverse`, handles arbitrary list lengths and duplicate elements; zero `native_decide`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mse-3626640` (29 pts)
- **Literature source:** Beukers & Zagier (1995) / Poonen (1998) five large primitive Fermat-Catalan solutions (MSE 3626640)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mse_3626640.main`); all 5 equations, positivity, pairwise `Nat.Coprime`, and cleared reciprocal exponent bounds verified by exact `norm_num`; zero `native_decide`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mse-4781908` (28 pts)
- **Literature source:** Doubled-graph reduction for weighted two-dominating-set problem (MSE 4781908)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mse_4781908.main`); bidirectional `↔` for arbitrary `V`, `G`, `k`; forward builds disjoint true/false layers of card `S.card`, backward projects smaller layer via pigeonhole; zero `native_decide`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mse-4782732` (27 pts)
- **Literature source:** Helfgott (2013) ternary Goldbach theorem restricted to odd n in [7, 99] (MSE 4782732)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mse_4782732.main`); all 47 odd values in `[7, 99]` witnessed by explicit prime pairs verified by kernel `norm_num`; note scope matches the registered finite interval `[7, 99]` verbatim, not all odd `n > 5`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mo-298479` (30 pts)
- **Literature source:** Clément L. Canonne (FnT TCS 2020, Ch. 2 end remark) refuting Paninski (2008) Lemma 2 (MO 298479)
- **Adversarial self-check:** Exact match (`¬ (type_of% @OMA.S_mo_298479.main)` via `OMA.disproof`); genuine non-degenerate counterexample at `d = 2` equiprobable bins (`p = ![1/2, 1/2]`), `m = 2` samples giving `LHS = 2 ≠ 1/2 = RHS`; zero `native_decide`, zero prior proof PRs.
- **Verbatim `#print axioms`:** `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mo-514052` (31 pts)
- **Literature source:** Descartes Circle Theorem (1643) & Lagarias-Mallows-Wilks (2002) inversive Gram factorization (MO 514052)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mo_514052.main`); proves both the general weighted inversive-distance Laplacian quadratic identity `kᵀ (degree W - laplacian W)⁻¹ k = 0` via `W = Pᵀ B P` (`B² = I`, `B 3 3 = 0`) and the pairwise externally tangent Descartes relation `kᵀ (L_{K₄} - 2I) k = 0` via `M⁻¹ = (1/4) M`; zero `native_decide`.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mo-506150` (31 pts)
- **Literature source:** Emanuel Sperner (1928), 'Ein Satz über Untermengen einer endlichen Menge', Math. Z. 27, 544–548 (MO 506150)
- **Adversarial self-check:** Exact match (`type_of% @OMA.S_mo_506150.main`); proves facets are inclusion-maximal proper faces hence an antichain in `Finset (Fin n)`, applying Mathlib `IsAntichain.sperner` (`#facets ≤ n.choose (n / 2)`); holds for all 0/1 polytopes (non-vacuous: e.g. 3-cube minus (1,1,1) has 7 facets ≤ 7.choose 3 = 35); zero `native_decide`, zero prior proof PRs.
- **Verbatim `#print axioms`:** `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

### `mo-265088` (31 pts)
- **Literature source:** Uri Bader (MathOverflow 265088 comment, 2017) refuting universal faithfulness of the quasiregular vector state for non-normal subgroups
- **Adversarial self-check:** Exact match (`¬ (type_of% @OMA.S_mo_265088.main)` via `OMA.disproof`); explicit finite counterexample `Γ = Equiv.Perm (Fin 3)`, `Λ = MulAction.stabilizer Γ 2`, `λ = swap 0 1 ∈ Λ`, `T = (1 - π(λ))* (1 - π(λ)) ∈ π(Γ)''`, `T.IsPositive` via `isPositive_adjoint_comp_self`, `quasiregularState T = 0` since `λ` fixes `1·Λ`, yet `T ≠ 0` since `λ` moves `(swap 0 2)·Λ`; zero `native_decide`, zero prior proof PRs.
- **Verbatim `#print axioms`:** `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`


## Excluded Statement-Trivialization & Stale Errata (Audited, Deliberately NOT Submitted for Cheap Points)

| Problem ID | Pts | Classification | Forensic Audit Finding |
|---|---:|---|---|
| `mo-149397` | 48 | `error` (misformalization) | `@Genbox` PR `#105818` replaced an open probability tail-bound question (i.i.d. positive RVs with finite mean and infinite variance) with trivial finite pigeonhole averaging `t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i`. |
| `mo-194855` | 48 | `error` (misformalization) | `@Genbox` PR `#102191` replaced the open minimal-monomial question for `S_n` (`n ≥ 4`) with the trivial 6-element `S_3` example already known by the asker (`decide`). |
| `oeis-a389614` | 16 | `bug` (vacuous `rfl`) | Statement defines `a n` directly equal to the closed-form RHS, making `main` a vacuous `rfl` tautology. |
| `oeis-a396354` | 15 | `bug` (vacuous `rfl`) | Statement defines `a n` directly equal to the polynomial RHS (`rfl` tautology). |
| `oeis-a327035` | 19 | `bug` (vacuous `Nat.zero_le`) | Statement asks `∀ n : ℕ, 0 ≤ a n` where `a : ℕ → ℕ` (type-level tautology `Nat.zero_le`). |
| `mse-3040258` | 23 | `dilemma` (ZFC-independent) | Proven independent of ZFC by Shelah (1998, `arXiv:math/9801155`); unprovable in Lean/ZFC without extra set-theoretic axioms. |

