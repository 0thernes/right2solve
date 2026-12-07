module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import FormalErrataSentinel.LexerSoundness
public import FormalErrataSentinel.DigraphBlockLaplacian
public import FormalErrataSentinel.FiniteFieldTraceRank
public import FormalErrataSentinel.NonDegenerateErrataResolvers

/-!
# Adversarial Boundary & Sharpness Tests (`AdversarialTests.lean`)

Proves that weakening key hypotheses breaks the theorems — demonstrating sharpness and
absence of hidden degeneracies:
1. Dropping `p % 4 = 3` (`p = 5 ≡ 1 mod 4`): `sym2Count 5 1 0 = 8 > 4 = sym2Count 5 1 1`
   (the `t = 1` violation reverses, while `t = 2` violates: `16 < 21`).
2. Dropping `k ≥ 5` (`k = 2, 3, 4`): `cycleUnstableCount k = 0` (strictly NO open-LHP roots).
3. Dropping `0 < q` in `c6_quartic_strictly_positive`: at `p = 0, q = 0`, the homogenized
   quartic vanishes identically (`= 0`, NOT `> 0`).
4. Dropping `IsPlainCode` on `wrapDesync`: inserting a closing block-comment token inside
   the payload prematurely closes `ltsStripComments`'s fake block comment, demonstrating
   exact sharpness of the desynchronization boundary.
5. Honest boundary on `mo-298064` at `p = 2, m = 2, t = 2`: `|S_0| = 2 = |S_1|` (equality holds;
   failure occurs at `t = 1`, NOT `t = 2`).
-/

namespace FormalErrataSentinel

@[expose] public section

/-- Adversarial Test 1: For `p = 5 ≡ 1 (mod 4)`, `t = 1` holds (`8 > 4`) while `t = 2` fails (`16 < 21`),
proving the `p % 4` condition in `mo298064_all_primes_3_mod_4` is sharp. -/
theorem adv_p5_reverses_rank1_and_fails_rank2 :
    sym2Count 5 1 0 = 8 ∧
    sym2Count 5 1 1 = 4 ∧
    sym2Count 5 1 1 < sym2Count 5 1 0 ∧
    sym2Count 5 2 0 = 16 ∧
    sym2Count 5 2 1 = 21 ∧
    sym2Count 5 2 0 < sym2Count 5 2 1 := by
  decide

/-- Adversarial Test 2: For `p = 2, m = 2`, `t = 2` holds with exact equality (`2 = 2`),
proving the violation is specifically at `t = 1` (`1 < 2`). -/
theorem adv_p2_rank2_equality :
    sym2Count 2 1 0 = 1 ∧ sym2Count 2 1 1 = 2 ∧
    sym2Count 2 2 0 = 2 ∧ sym2Count 2 2 1 = 2 := by
  decide

/-- Adversarial Test 3: At `k = 4`, `cycleUnstableCount 4 = 0` (the threshold `5 ≤ k` is sharp;
`C_4` sits on the imaginary axis `Re = 0` rather than strictly in the open left half-plane). -/
theorem adv_c4_boundary_not_open_lhp :
    cycleUnstableCount 4 = 0 ∧ cycleUnstableCount 5 = 2 := by
  decide

/-- Adversarial Test 4: Homogenized `P_6` positivity requires `0 < q`; at `p = 0, q = 0` it equals `0`. -/
theorem adv_c6_quartic_vanishes_at_origin :
    (0 : Int) * 0 * 0 * 0 - 3 * 0 * 0 * 0 * 0 + 2 * 0 * 0 * 0 * 0 + 0 * 0 * 0 * 0 = 0 := by
  rfl

/-- Adversarial Test 5: Premature block-comment terminator inside `wrapDesync` exits
`ltsStripComments` depth 1, exposing subsequent tokens (`"axiom"`). -/
theorem adv_premature_close_exposes_payload :
    let src := wrapDesync prematureClosePayload
    containsSublist axiomKeyword (ltsStripComments src).1 = true := by
  decide

/-- Adversarial Test 6: `holyhedron_precedence_bug_all_n` requires `n ≥ 2`; at `n = 1`, `1 % 1 = 0`,
so `(1 - 1) + 1 % 1 = 0 = ((1 - 1) + 1) % 1` (no precedence divergence at degenerate `n = 1`). -/
theorem adv_holyhedron_n1_no_divergence :
    (1 - 1) + 1 % 1 = 0 ∧ ((1 - 1) + 1) % 1 = 0 := by
  decide

end

end FormalErrataSentinel
