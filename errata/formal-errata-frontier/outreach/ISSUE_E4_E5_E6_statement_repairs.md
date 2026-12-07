<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Title: Errata (E4, E5, E6): Missing guards / operator-precedence bug causing vacuous disproofs of Manin, Bost, and Holyhedron conjectures

Hello Left to Solve maintainers (cc `@whiteblueman`, `@fisherTURBOSACADO`, `@Tister`, `@geoffreybyers`),

At commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`, we verified three unreviewed statement bugs whose merged disproofs exploit edge-case degeneracies rather than the intended conjectures:

## 1. E4 — `wp-manin-conjecture` (Missing `2 ≤ n` Dimension Guard)
- **Statement:** `statements/wp-manin-conjecture.lean`
- **Defect:** Constrains `1 ≤ d` and `d ≤ n` without `2 ≤ n`, allowing `n = 1, d = 1, F(X₀, X₁) = X₀` (a 0-dimensional singleton `{[0 : 1]} ⊂ ℙ¹(ℚ)` with constant point count `1`), which `proofs/wp-manin-conjecture.lean` uses to refute Manin's Conjecture.
- **1-Line Fix:** Add `(hn : 2 ≤ n)`. Under `n = 2, d = 1` (`ℙ¹ ⊂ ℙ²`), we machine-checked the exact anticanonical point count $N_{\mathbb{P}^1,-K}(M^2) = 4\sum_{k=1}^M \varphi(k)$ and non-asymptotic linear growth bounds $\frac{1}{2}M^2 + 2 \le N(M^2) \le 2M^2 + 2$ (`LTSFormalErrata.ManinRepair`).

## 2. E5 — `wp-bost-conjecture` (Missing `T1Space` / `T2Space` Separation Axiom)
- **Statement:** `statements/wp-bost-conjecture.lean`
- **Defect:** `IsModelForFiniteSubgroups` omits Hausdorff/`T1` separation, allowing `proofs/wp-bost-conjecture.lean` to instantiate `TwoPt` with the indiscrete topology (`TopologicalSpace := ⊤`), which is contractible but fails `T0`.
- **1-Line Fix:** Require `[T2Space X]` (or `[T1Space X]` + CW/locally-compact properness). We proved constructively (`LTSFormalErrata.BostTopologyRepair.finite_t1_connected_card_le_one`) that every finite connected `T1` space has cardinality `≤ 1`, completely blocking `TwoPt` and all finite indiscrete models.

## 3. E6 — `wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron` (`j + 1 % n ≠ i` Precedence Bug)
- **Statement:** `statements/wp-what-is-the-lowest-number-of-faces-possible-for-a-holyhedron.lean`
- **Defect:** Writes `j + 1 % n ≠ i`, which Lean 4 parses as `j + (1 % n) ≠ i`. For all `n ≥ 3`, `(i, j) = (0, n - 1)` passes the guard (`(n - 1) + 1 = n ≠ 0`), requiring adjacent edges `e₀` and `e_{n-1}` (which share vertex `v₀`) to be disjoint. Thus no simple polygons exist and holyhedra are vacuously refuted, contradicting Vinson (2000) and Hatch (2003).
- **1-Line Fix:** Parenthesize `(j + 1) % n ≠ i`. We verified universal vacuity under the buggy precedence and constructed an explicit integer-coordinate 2D punctured face witness under the repaired guard (`LTSFormalErrata.HolyhedronRepair`).

Full six-kernel Lean 4.35.0 reproductions and repairs are archived at `https://github.com/0thernes/lts-formal-errata-frontier`.

Best regards,  
Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
