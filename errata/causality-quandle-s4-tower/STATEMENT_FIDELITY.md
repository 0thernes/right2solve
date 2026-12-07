# Statement Fidelity & Non-Vacuity Audit (`STATEMENT_FIDELITY.md`)

This ledger verifies that every Lean 4.35.0 theorem statement in `lean/LtsCausality/` faithfully matches the literal mathematical or audited LeftToSolve specification without hidden vacuity, weakened quantifiers, or axiom smuggling.

## 1. Mathematical & Audited-Target Statement Mapping

| Module & Theorem | Literal Source Statement / Target | Formalization Fidelity Check | Non-Vacuity Witness |
|---|---|---|---|
| `GroupCore.dih_hh_exact_formula` | Number of conjugation-quandle homomorphisms $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(D_n))$ (`Fan 2025`, §4.3) | `Dih n` proven to satisfy all group axioms (`Grp`); `HH G` encodes exact Hopf-sum crossing equations $x_1 x_3 = x_3 x_1$, $x_4 x_3 = x_3 x_4$, $x_2 = x_3$; exact cardinality bijection to `n^3+3n^2+4n` (odd) / `n^3+6n^2+16n` (even). | `NonVacuity.nonvac_dihedral_d5` (`220 ≠ 160`, explicit non-commuting central triple on $D_5$). |
| `AllenSwenbergClasp.central_by_metabelian_left_inv` & `right_inv` | Universal equivalence $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$ whenever $[G'', G] = 1$ (`Allen–Swenberg 2021`, `Fan 2025`) | Models the exact 45-crossing block geometry (`twist6` + `claspCore` + `claspOut` + bridge arcs) chained across arbitrary block count $m : \mathbb{N}$; proves two-sided inverse + generated-subquandle invariance (`canonical_wing_in_subquandle`). | `NonVacuity.nonvac_sl23_nogo` (explicit non-metabelian group $\mathrm{SL}(2, \mathbb{F}_3)$ with $[G'', G] = 1$, $1{,}824 = 1{,}824$). |
| `S4CausalityTower.S4.s4_exponential_tower_exact` | Exact coloring count $|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m$ for all $m \ge 0$ | Exact semidirect-product $S_4 \cong V_4 \rtimes S_3$ proven to satisfy `Grp`; cast-free constructive two-sided bijection (`s4ASm_left_inv`, `s4ASm_right_inv`) between `ASm S4 m` and fiber sum; exact closed form by induction on $m$. | `NonVacuity.nonvac_s4_fourfold_branching` (explicit 3-cycle twist ratio exhibiting 4 distinct clasp lifts recovering wing outputs); `AdversarialTests.s4_not_central_by_metabelian`. |
| `SkewesCollapse.offset_Li_collapses_skewes_to_2` & `principal_li_exceeds_pi_all_2_to_200` | LTS PR #213545 (`wp-what-is-the-smallest-skewes-s-number`): offset $\mathrm{Li}(2)=0$ vs. true principal-value $\mathrm{li}(n) > \pi(n)$ | Proves any $L:\mathbb{N}\to\mathbb{Z}$ with $L(0), L(1) \ge 0$ and $L(2)=0$ forces least crossing at $2$; proves $237$ rational Taylor lower bounds for $\mathrm{li}(n)$ exceed exact trial-division $\pi(n)$ for every $2 \le n \le 200$. | `NonVacuity.nonvac_skewes_offset_collapse` (`pi(2)=1 > 0`, `li(2) > 1045/1000 > 1`). |
| `SierpinskiVacuity.mo_263955_vacuity_collapse` | LTS `proofs/mo-263955.lean`: `T2Space (Opens X)` + `sierpinskiExponential` | Zero-Mathlib constructive definition of topological space, continuous maps, $T_0/T_1/T_2$, and `IsSierpinskiExponential`; proves $T_1$ (hence $T_2$) forces $X \to \mathrm{False}$. | `NonVacuity.nonvac_sierpinski_repair` (`X = Unit` satisfies `T0` and `IsSierpinskiExponential`, fails `T1` and `T2`). |
| `LtsSoundnessMetatheory.{live_lts_incentive_inverted, buggy_lint_accepts_dos_payload, safeEval_sound_and_bounded}` | LTS `/api/solved` incentive game & `tools/lint.py:597-600` regex `[\d\s+*()]+` + `eval()` | Exact character-level model of `[\d\s+*()]+` accepting `2**2**2**2**2`, exact lower bound $10^{19659} < 2^{65536}$, and sound bounded AST evaluator rejecting `**` and overflow. | `NonVacuity.nonvac_safe_eval` + `AdversarialTests.safeEval_rejects_overflow`. |

## 2. Independent Signature Lock Verification

Both blind challenge interfaces match their verified solution modules **character-for-character on every theorem signature** (enforced by `scripts/verify_six_kernels.py`):
- `lean/Challenge.lean` ↔ `lean/Solution.lean`: **7/7** theorem signatures matched exactly.
- `lean/PalomarChallenge.lean` ↔ `lean/PalomarSolution.lean`: **2/2** theorem signatures matched exactly.
- Negative Tamper Gate: mutating a theorem target to `1032 = 160` is rejected by `lean` with exit code `1`.

## 3. Axiom Hygiene

All 60 headline theorems depend strictly on a subset of `{propext, Quot.sound}` (**0** occurrences of `Classical.choice`, **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** custom axioms), independently confirmed by `lean/VerifyAxioms.lean` and `nanoda_bin` with `unpermitted_axiom_hard_error: true`.
