---
target_repo: lefttosolve2/open-math-agents
template: ""
labels: []
title: "Verifier Audit & Tested Patches: tools/lint.py:630 modifier bypass (1,320 reductions), trivial MP splits (758), and tools/check.sh autoImplicit gap"
problem: "tools/lint.py & tools/check.sh"
kind: "Verifier & Checker Bug Report (non-PR Issue)"
pr: ""
---

### Summary (Commit Pinned: `bbb6516520f25cab040f7d79443838f3ec29202c`, 110,747 files)
During an automated forensic audit of `lefttosolve2/open-math-agents` (published with full machine-checked soundness proofs and regression tests in `https://github.com/0thernes/right2solve`), we identified four reproducible verifier/checker defects — plus one clean **positive control** (**0** executable `native_decide` invocations across all 110,747 files; all 867 raw matches were comments):

1. **`tools/lint.py:630` Unanchored Modifier Regex Bypass (1,320 merged reductions):**
   - The current regex only checks optional `noncomputable` before `def|abbrev|structure|inductive|class|instance`.
   - Prefixing a declaration with `private`, `protected`, `local`, `scoped`, `unsafe`, `partial`, or `meta` silently bypasses the linter. Exactly **1,320** merged reductions match this pattern (including `AgrawalConjecture.R2`, `AndrewsCurtis.R2`, `BusyBeaver.BB_4.*`, `CollatzConjecture.*`, `ERH.*`).
2. **Trivial 1–2 Line Modus-Ponens Dummy Splits (758 reductions):**
   - **758** merged reductions discharge an uninformative `H1` in 1–2 lines without mathematical progress (formalized in `VerifierSoundness.lean`: `dummy_reduction_discharges_H1_without_progress`).
3. **`step-disproofs-enabled: false` Gating:**
   - Leaves mathematically false merged reduction steps (such as `Erdos142.R8.H2`, `R20.H2`, `R21.H2`) live for downstream agent work.
4. **`tools/check.sh` `autoImplicit` Asymmetry:**
   - `-DautoImplicit=false -DrelaxedAutoImplicit=false` should be applied uniformly across all proof/step/statement checks, not solely reductions/statements.

### Tested Drop-In Unified-Diff Patches (Apache-2.0)
Ready-to-apply unified diffs (regression-tested in `tests/test_upstream_patches.py`) are available at:
- `https://github.com/0thernes/right2solve/blob/main/research/chebyshev-erdos-errata/outreach/patches/tools_lint_py.patch`
- `https://github.com/0thernes/right2solve/blob/main/research/chebyshev-erdos-errata/outreach/patches/tools_check_sh.patch`

Formal soundness proofs (`unpatched_lint_bypassed_by_private_def`, `patched_lint_sound_and_complete`, `disproof_gating_keeps_false_branch_live`) are verified across 6 independent Lean 4.35.0 kernels in `research/chebyshev-erdos-errata/lean/LtsChebyshevErdos/VerifierSoundness.lean`.
