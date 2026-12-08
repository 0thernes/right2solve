import OMAStatements.S_oeis_a357127

/-!
Prepared drop-in for `tools/check.sh` on `oeis-a357127`.

Lean pin: `leanprover/lean4:v4.33.1` (see `../lean-toolchain`).
Import and theorem name are what `tools/check.sh` audits for a disproof:
`theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main)`.

The integers are the ones proved, under the same greatest-prime-factor
definition of `a`, by
`LtsErrata.BourasA357127Resolution.bouras_conj2_minimal_nontrivial_refutation`.
This file was not elaborated against `OMAStatements` in the right2solve CI.
Do not treat it as a passed `tools/check.sh` run.
-/

open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := by
  intro h
  have h35 : a 35 = 97 := by
    unfold a A081257
    decide +kernel
  have h61 : a 61 = 97 := by
    unfold a A081257
    decide +kernel
  have hpair : a 35 = a 61 := h35.trans h61.symm
  have hg := (h.2 35 61 (by decide) (by decide) (by decide) hpair).1
  have hgcd : Nat.gcd (35 ^ 2 + 35 + 1) (61 ^ 2 + 61 + 1) = 1261 := by decide
  rw [h35, hgcd] at hg
  norm_num at hg
