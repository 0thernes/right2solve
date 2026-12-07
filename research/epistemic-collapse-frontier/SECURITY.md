# Security Policy (`SECURITY.md`)

## Scope
`lts-epistemic-collapse-frontier` is an offline formal-verification and scientific-audit repository. No network services, web servers, or credentialed endpoints run inside this codebase.

## Security & Integrity Invariants
- Zero secrets, API tokens, or private keys are stored in git (`.gitleaks.toml` + `.gitignore` enforce `.env` exclusion).
- All Lean 4.35.0 proofs exclude `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `native_decide`, and `sorry` (`scripts/verify_lean_six_kernels.py`).
- All Rust oracle code enforces `#![forbid(unsafe_code)]`; ISO C11 code is built with `-Wall -Wextra -Werror -Wconversion -Wshadow` and verified under `-fsanitize=undefined` (UBSan).

## Reporting a Vulnerability or Proof-Soundness Defect
If you identify a soundness issue, axiom leak, patch regression, or security defect, please contact Alexander Stephen Donahue at `0_0@0thernes.art` (ORCID `0009-0006-8168-9648`) with a minimal reproducible test case. Reports are acknowledged within 72 hours.
