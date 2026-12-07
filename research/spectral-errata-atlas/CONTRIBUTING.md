<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Contributing to `lts-spectral-errata-atlas`

Independent replications, counterexamples, mathematical extensions (such as full zero-Mathlib mechanization of $m$-dimensional quadratic Gauss sums for Link 3), and bug reports are welcome.

## Ground Rules
1. **Formal integrity:** No `sorry`, `admit`, `native_decide`, `decide +native`, `unsafe`, `partial`, `@[extern]`, `@[implemented_by]`, custom `axiom`, or `Classical.choice` in any Lean proof module (`lean/PalomarChallenge.lean` holds intentional challenge stubs only).
2. **Exact evidence:** Every reported count, digest, timing, or bibliographic reference must be produced by running the repository scripts on the current tree (zero fabricated numbers).
3. **Coordinated disclosure:** Never post concrete exploit strings targeting third-party pre-compile scanners in public issues or pull requests; follow `SECURITY.md`.
4. **Licensing:** Code contributions are licensed under `Apache-2.0`; documentation, manuscript, and dataset contributions are licensed under `CC-BY-4.0`.

## Quick Check Before Submitting
```bash
python scripts/verify_lean_six_kernels.py
python scripts/run_polyglot_stack.py
python -m pytest -v tests/test_all.py
python scripts/check_readme_axioms.py
pwsh -NoProfile -File scripts/Audit-Repo.ps1 -Path .
```
