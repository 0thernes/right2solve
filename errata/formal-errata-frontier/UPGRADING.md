<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Upgrading & Deprecation Policy (`UPGRADING.md`)

## Current Release: `v1.0.0`
`v1.0.0` is the initial stable release of `lts-formal-errata-frontier`, pinned to:
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (`lean/lean-toolchain`)
- Upstream Left to Solve audit target: `lefttosolve2/open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319`

## Stability & Compatibility Guarantees
- All exported theorem names under `Palomar.*` (`lean/PalomarSolution.lean`) and `LTSComparator.*` (`lean/Solution.lean`) follow Semantic Versioning (`VERSION`).
- Upgrading to a newer Lean 4 toolchain requires re-running `python scripts/verify_lean_six_kernels.py` and confirming `results/lean_axioms.txt` preserves strictly zero `Classical.choice` (`[propext, Quot.sound]` only).
- Adding newer Left to Solve audit commits in future `1.x` releases will append versioned snapshots under `data/lts_evidence/` without mutating the frozen `bbebac78` fixtures.
