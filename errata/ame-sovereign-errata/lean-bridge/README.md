<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Mathlib bridge lane (Lean 4.33.1)

This directory holds 8 standalone Lean files that import **Mathlib** and, for the three
`OpenQuantumProblem35_*` files, **FormalConjectures**. It has no `lakefile`, so
`scripts/build_all_lean.sh` and the zero-Mathlib CI jobs do not build it. The new
`lean-toolchain` here only records the pin `leanprover/lean4:v4.33.1`, the same pin
that upstream `lefttosolve2/open-math-agents` and `google-deepmind/formal-conjectures` use.
The choice to keep this lane apart from the zero-Mathlib `lean/` package (Lean 4.35.0) is
recorded in [`../docs/adr/0001-dual-lean-toolchain-isolation.md`](../docs/adr/0001-dual-lean-toolchain-isolation.md).

## Status: stored receipt, not re-run in this repository's CI

| File | Theorem/lemma declarations (static count) | Stored bridge receipt |
| --- | ---: | --- |
| `MO107437_NonDegenerateRepair.lean` | 1 | pass, `[propext, Classical.choice, Quot.sound]` |
| `MO217457_NonDegenerateRepair.lean` | 2 | pass, `[propext, Classical.choice, Quot.sound]` |
| `MO298064_NonDegenerateRepair.lean` | 1 | pass, `[propext, Classical.choice, Quot.sound]` |
| `MO331165_NonDegenerateRepair.lean` | 2 | pass, `[propext, Classical.choice, Quot.sound]` |
| `OEIS_A357127_CompleteRepair.lean` | 4 | pass, `[propext, Classical.choice, Quot.sound]` |
| `OpenQuantumProblem35_ame_10_6_open_R1_H2.lean` | 6 | pass, `[propext, Classical.choice, Quot.sound]` |
| `OpenQuantumProblem35_ame_11_3_open_R1_H2.lean` | 4 | pass, `[propext, Classical.choice, Quot.sound]` |
| `OpenQuantumProblem35_ame_8_6_and_11_6_open_R1_H2.lean` | 5 | pass, `[propext, Classical.choice, Quot.sound]` |

The receipt is [`../results/mathlib_bridge_report.json`](../results/mathlib_bridge_report.json)
(`all_passed: true`, toolchain `leanprover/lean4:v4.33.1`). It was produced by
[`../scripts/verify_mathlib_bridge.py`](../scripts/verify_mathlib_bridge.py) on a Windows host
against a local prebuilt formal-conjectures checkout. That script hard-codes Windows paths, so it
does not run on Linux CI, and the right2solve CI does not re-check these 8 files.
A static scan finds no `sorry`, `native_decide`, or custom `axiom` in them. That is not a kernel check.

To re-check a file, use a formal-conjectures checkout at the upstream pin with Lean 4.33.1:

```bash
cd <formal-conjectures checkout>
lake env lean /path/to/right2solve/errata/ame-sovereign-errata/lean-bridge/<file>.lean
```

These files are **not** marked LTS-ready. `tools/check.sh` on `lefttosolve2/open-math-agents` has not been run on them from this repository.
