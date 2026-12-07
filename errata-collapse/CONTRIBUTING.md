<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing

Thank you for your interest in auditing or extending `lts-errata-collapse-suite`.

- Open an issue using `.github/ISSUE_TEMPLATE/erratum-report.yml` or `bug-report.yml` with an exact commit SHA, minimal reproduction, and 10-class finding label (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
- Every new Lean 4 proof must compile cleanly under `leanprover/lean4:v4.35.0` with `autoImplicit = false`, a Palomar `module` header, zero `sorry`/`admit`/`native_decide`/custom axioms, and pass `lake comparator --paranoid`.
- All contributions are strictly scholarly, objective, and collegial.
