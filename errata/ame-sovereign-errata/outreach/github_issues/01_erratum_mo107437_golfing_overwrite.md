# Erratum & Non-Degenerate Repair: `mo-107437` Post-Review Golfing Overwrite

- **Target Repository:** `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`)
- **Problem ID:** `mo-107437` (`statements/mo-107437.lean`, `proofs/mo-107437.lean`)
- **Attribution / Context:** Credit `@koolkao` (wiki decl credit), `@Cameron-Lyons`, PR #35021
- **Audit Taxonomy Class:** `bug` (post-review proof-golfing overwrite causing `open_review.json` desync)

## Summary
`content/open_review.json` lists `mo-107437` as `"confirmed"` based on a non-degenerate directed 4-cycle (`C_4`) counterexample. However, at commit `9db35619ffed296f7d6feac02667428f597e31d8`, `proofs/mo-107437.lean` uses the degenerate `1 x 1` zero matrix (`0 : Matrix (Fin 1) (Fin 1) ℝ`), which vacuously satisfies the 0–1 and strong-connectivity predicates only because `n = 1` has no distinct vertices.

## Machine-Checked Non-Degenerate Repair
We provide a complete, drop-in Lean 4.33.1 Mathlib repair (`lean-bridge/MO107437_NonDegenerateRepair.lean`) restoring the genuine strongly connected, loop-free directed 4-cycle `C_4` (`n = 4`) with exact eigenvector `v = (-i, 1, i, -1 | 1, i, -1, -i)` for eigenvalue `λ = i` (`Re(i) = 0`), verified with zero `sorryAx` and standard axioms `[propext, Classical.choice, Quot.sound]`.

Additionally, our zero-Mathlib Lean 4.35.0 module (`lean/LTSAudit/CycleBlockSpectrum.lean`) proves the complete constructive Hermite–Biehler / Routh–Hurwitz spectral phase transition for all directed cycles `C_n` (`n ≥ 2`): `C_2, C_3` strictly stable, `C_4` critical (`λ = ±i`), and all `C_n` (`n ≥ 5`) strictly unstable.

## Suggested Upstream Actions
1. Replace `proofs/mo-107437.lean` with the non-degenerate `C_4` proof (or tighten `statements/mo-107437.lean` to require `2 ≤ n` and loop-free edges `∀ i, A i i = 0`).
2. Pin `content/open_review.json` entries to reviewed proof blob hashes so future golfing PRs cannot silently swap reviewed constructions for degenerate witnesses.
