<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Threat Model

| Threat Vector | Mitigation in `lts-errata-collapse-suite` | Verification Evidence |
|---|---|---|
| Kernel soundness bug (cf. Lean #14576) | Replay all 8 challenge theorems across 6 independent kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`) | `lake comparator --paranoid` exit 0 |
| Hidden `sorryAx`, `_native`, or custom axioms | Zero forbidden tokens outside `Challenge.lean`; verbatim `#print axioms` audit drift-checked against `README.md` | `results/AXIOMS.txt`, `scripts/check_readme_axioms.py` |
| Vacuous hypotheses in our own theorems | Explicit constructive witness lemmas for every hypothesis bundle + adversarial small-case & negative tests | `lean/NonVacuity.lean`, `lean/AdversarialTests.lean`, `test_negative_lean_kernel_rejects_false_theorems` |
| Integer overflow or UB in native code | Safe Rust (`#![forbid(unsafe_code)]`), exact 128-bit integer arithmetic in Zig/C11/ASM/C++20, 30,000 ASM differential checks, CI ASan/UBSan run | `engines/`, `.github/workflows/ci.yml` |
| Accidental disclosure of unpatched upstream security exploits | Strict `.gitignore` rule on `PRIVATE_SECURITY_ADVISORY/` verified via `git check-ignore`; `gitleaks` CI scan | `.gitignore`, `docs/adr/0002-responsible-disclosure-separation.md` |
