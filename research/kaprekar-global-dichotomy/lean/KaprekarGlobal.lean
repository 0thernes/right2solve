-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-
# Global Unconditional 5D Homogeneous Kaprekar Period Dichotomy (`KaprekarGlobal`)

Resolves Open Problem 4.2 of Donahue (2026) completely in zero-Mathlib,
zero-`Classical.choice` Lean 4.35.0:
1. Unconditional Global Period Dichotomy over ALL of `ℕ⁵` (removing the cone hypothesis):
   every periodic point `homogIter L x = x` (`L > 0`) satisfies `homogIter 2 x = x ∨ homogIter 3 x = x`.
2. Complete Classification of All Exterior Periodic Points (`2*u > v4`):
   exact 6-family classification (4 fixed-point families + 2 unique 1-parameter bridges).
3. Strictly exterior periodic orbits are exclusively fixed points.
-/

import KaprekarGlobal.ConeDichotomy
import KaprekarGlobal.GlobalDichotomy
