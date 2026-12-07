# CONTRIBUTING.md

Contributions, mathematical corrections, and additional independent kernel checks are welcome:
1. Never introduce `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `@[extern]`, or custom `axiom` into proof modules.
2. Run `python3.13 scripts/verify_all.py` and verify `0` warnings and `all_passed: true` before submitting.
3. Preserve dual licensing: code under `Apache-2.0` (`LICENSE`), documentation and manuscripts under `CC-BY-4.0` (`LICENSE-DOCS`).
4. Respect Build Standard v1.2.0 rules `R1`–`R8` (commit straight to `main`, zero fabricated metrics, explicit 10-class finding taxonomy).
