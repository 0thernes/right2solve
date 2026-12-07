# Constructive Tooling Patch: Closing `tools/lint.py:630` Modifier Bypass (1,320 Files), Trivial MP Splits (758 Files), and `tools/check.sh` `autoImplicit` Gap

- **Repository & Commit Pinned:** `lefttosolve2/open-math-agents` @ `bbb6516520f25cab040f7d79443838f3ec29202c` (110,747 files, audited 2026-12-06)
- **Attached Tested Patches:**
  - `outreach/patches/tools_lint_py.patch`
  - `outreach/patches/tools_check_sh.patch`
- **Finding Classifications (R7):** `hole` (line-630 modifier regex bypass), `gap` (trivial 1–2 line modus-ponens splits, `FORMULA_BY_PERSON_ONLY` 3/229 coverage, `autoImplicit` asymmetry), `concern` (`Erdos1052` 5,422 reductions = 23.07% of corpus; 8 `by classical` wrappers)
- **Positive Control:** Across all 110,747 files, our comment-stripping parser confirmed **0 executable `native_decide` invocations** (all 867 raw matches were comments). That check in LTS is currently working cleanly!

## Verified Defects & Root Causes
1. **`tools/lint.py:630` Unanchored Modifier Regex Bypass (1,320 merged reductions):**
   - The current regex only checks optional `noncomputable` before `def|abbrev|structure|inductive|class|instance`.
   - Prefixing any declaration with `private`, `protected`, `local`, `scoped`, `unsafe`, `partial`, or `meta` (e.g., `private noncomputable def eChar`) silently evades the linter. Across commit `bbb65165...`, **1,320 merged reductions** match this pattern (samples include `AgrawalConjecture.R2`, `AndrewsCurtis.R2`, `BusyBeaver.BB_4.*`, `CollatzConjecture.*`, `ERH.*`).
2. **Trivial 1–2 Line Modus-Ponens Dummy Splits (758 reductions) & `Erdos101` / `Erdos1052` Inflation:**
   - **758** merged reductions consist of trivial 1–2 line modus-ponens splits discharging an uninformative `H1` without mathematical progress (formalized in `VerifierSoundness.lean`: `dummy_reduction_discharges_H1_without_progress`).
   - `Erdos1052.erdos_1052` alone accounts for **5,422 / 23,506 (23.07%)** of all reductions; `Erdos101.erdos_101` has **64** parallel top-level reductions (`R1..R64`, including unrelated geometry dummy theorems in `R44..R64`).
3. **`step-disproofs-enabled: false` Gating:**
   - Leaving step disproofs disabled allows false merged branches (such as `Erdos142.R8.H2`, `R20.H2`, `R21.H2`) to remain live targets for downstream agents.
4. **`tools/check.sh` `autoImplicit` Asymmetry:**
   - `-DautoImplicit=false -DrelaxedAutoImplicit=false` should be enforced uniformly across proofs and steps, not solely on reductions/statements, to prevent accidental universally quantified free variables from silently typechecking.

## Ready-to-Apply Unified-Diff Patches
Both patches in `outreach/patches/` are minimal, drop-in unified diffs regression-tested in `tests/test_upstream_patches.py`:
- `outreach/patches/tools_lint_py.patch`: updates the modifier-prefix regex to catch `private|protected|local|scoped|noncomputable|unsafe|partial|meta`, guards 1–2 line modus-ponens splits, and enables step disproofs.
- `outreach/patches/tools_check_sh.patch`: passes `-DautoImplicit=false -DrelaxedAutoImplicit=false` uniformly across all Lean verification modes.
