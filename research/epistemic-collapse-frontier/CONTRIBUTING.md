# Contributing (`CONTRIBUTING.md`)

Contributions that strengthen mathematical rigor, expand zero-choice Lean 4.35.0 proofs, improve differential test coverage, or refine constructive upstream errata are welcome.

## Standards
1. **Commit Straight to `main` (Build Standard v1.2.0 `R1`–`R3`):** Zero commit/push friction, no git hooks, informational CI.
2. **Formal Invariants:** Every non-Challenge Lean module must pass `lake build --wfail` with zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`, and full 6-kernel acceptance (`scripts/verify_lean_six_kernels.py`).
3. **Differential Consensus:** Any oracle change must preserve the unanimous 4-way FNV-1a64 consensus digest (`scripts/run_polyglot_stack.py`) and pass `pytest -q`.
4. **Tone & Ethics:** All outreach reports, patches, and correspondence must remain strictly polite, factual, verifiable, and non-abusive.
5. **Licensing:** Code contributions are licensed under `Apache-2.0`; documentation and manuscript contributions under `CC-BY-4.0`.
