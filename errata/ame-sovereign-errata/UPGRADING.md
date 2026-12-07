# UPGRADING.md

- **v1.0.0:** Initial sovereign release. No breaking upgrades from prior versions.
- When upgrading the Lean 4 toolchain (`lean/lean-toolchain`), re-run `scripts/verify_six_kernels.py` and update the verbatim `#print axioms` section in `README.md` (verified by `scripts/check_readme_axioms.py`).
