# Live 2026-12-07 Corpus-Wide Verification & Pending Loophole Discoveries

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, GitHub / LTS handle `0thernes`)
- **Live Upstream Head Audited:** `lefttosolve2/open-math-agents` commit `08db28fcd5c34e119dc4505b2efe16e15fa0b543` (`2026-12-07T12:30:42Z`)
- **Full Corpus Tarball Streamed:** `47,836` proofs, `38,807` statements, `23,506` reductions

## Newly Audited Unreported Pending Loopholes (Zero Existing Issues on 2026-12-07)

1. **`mo-187176`** (PR `#205655` by `@faddat`, pending):
   - Accepted 5-line `OMA.disproof` instantiates `X = Empty` (`∅ ≃ₜ (Bool → ∅)`), exploiting the omission of `[Nonempty X]` in a MathOverflow question on compact Hausdorff spaces.
2. **`mo-450033`** (PR `#206194` by `@cdev9`, pending):
   - Statement docstring explicitly states: *"The counterexample lives on the ordinary Euclidean plane."* Accepted 11-line `OMA.solution` instead instantiates 0-dimensional `E = Fin 0 → ℝ` and the disconnected 3-point 0-manifold `((Fin 0 → ℝ) ⊕ (Fin 0 → ℝ)) ⊕ (Fin 0 → ℝ)`, fixing one isolated point and swapping the other two (`Diffeomorph.sumComm`), where every order-`n` derivative vanishes vacuously via `Subsingleton.elim _ _`.
3. **`mo-476567`** (PR `#172015` by `@AndrewG179`, pending):
   - Statement quantifies over arbitrary subsets `S : Set M` instead of the whole Riemannian manifold `M`, letting the 9-line `OMA.disproof` pick the half-line `S = Set.Ici 0 ⊂ ℝ` with `m = 1` pivot `p 0 = 0` (`dist 0 x = x` is trivially injective on `[0, ∞)`), disproving `finrank ℝ ℝ + 1 ≤ 1`.

## Confirmed Maintainer-Reviewed Errata + Non-Degenerate Six-Kernel Repairs

- **`oeis-a357127`** (PR `#122955` / `#49510` / `#24312`, `confirmed`): Post-review golfing overwrite to degenerate `a(2)=a(3)=1`. Repaired with six-kernel Lean 4.35.0 + Lean 4.33.1 Mathlib **universal proof of Bouras Conjecture 1**, exact GCD obstruction formula, and minimal non-degenerate `(35, 61)` refutation (`a=97, gcd=1261=97*13`; `206` counterexamples for `n <= 5000`).
- **`mo-217457`** (PR `#126981` / `#28432`, `confirmed`): Post-review golfing overwrite to degenerate `(X, 0, 0)`. Repaired with strictly non-degenerate symmetric PMF `P(0,0,0)=1/4, P(1,1,1)=3/4` and exact period-3 determinants `D_1 = [1, 16, 10, ...]`, `D_2 = [-7, -1, -16, -10, ...]`.
- **`mo-331165`** (PR `#116248` / `#24394`, `confirmed`): Degenerate constant density `ρ = 1` (`∇ρ ≡ 0`). Repaired with smooth non-constant `ρ = e^x, v = (0, e^-x, 0)`.
- **`mo-298064`** (PR `#99875` / `#24510`, `confirmed`): Degenerate `Empty` (`0x0`) / `1x1` witness. Repaired with infinite non-degenerate `2x2` rank-1 counterexample family for every prime `p ≡ 3 (mod 4)` (`|S_0| = 0 < p + 1 = |S_a|`).
- **`mo-107437`** (PR `#102753` / `#35021`, `confirmed`; separately reported in `#221481`): Post-review golfing overwrite to `1x1` zero matrix (`Fin 1`). Repaired with strongly connected loop-free `C_4` + exact zero-`Classical.choice` Routh–Hurwitz spectral phase-transition theorem for all directed cycles `C_n` (`n >= 2`).
- **`OpenQuantumProblem35.ame_10_6_open.R1.H2`** (still unsolved on `2026-12-07` commit `08db28fc`): Complete zero-`sorryAx` Lean 4.33.1 `FormalConjectures` proof in `lean-bridge/OpenQuantumProblem35_ame_10_6_open_R1_H2.lean`, paired with six-kernel Lean 4.35.0 certification of `|W_5>` as `AME(6,2) / [[6,0,4]]_2`.
