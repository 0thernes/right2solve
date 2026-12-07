# Threat Model (`lts-errata-ame-sovereign`)

## Trust Boundaries & Assets

| Layer | Trust Status | Primary Threats | Mitigations Implemented |
|-------|-------------|-----------------|-------------------------|
| Zero-Mathlib Lean 4.35.0 Core (`lean/`) | **Formal Proof Trust Base** | Kernel bug, hidden `sorryAx`, `native_decide`, custom `axiom`, signature drift, vacuous statement | Re-verified across **6 independent kernels** (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`); `VerifyAxioms.lean` (36 theorems); Palomar signature check (7/7); live negative tamper gate; `NonVacuity.lean` & `AdversarialTests.lean` |
| Mathlib + `FormalConjectures` Bridge (`lean-bridge/`) | **Upstream Formal Bridge** | `sorryAx` leakage, signature mismatch against `FormalConjectures` | Direct import of `FormalConjectures.OpenQuantumProblems.35`; `#print axioms` audited on all 8 files (`0 sorryAx`) |
| 11-Engine Polyglot & Quantum Stack | **Outside Lean Trust Base** (Differential Cross-Check Only) | Memory corruption (UB), floating-point drift, PRNG misrepresentation | Safe Rust `#![forbid(unsafe_code)]`; ISO C11 `-Werror -Wconversion -Wshadow` + live `-fsanitize=undefined` UBSan; 6/6 C11 mutation kill rate; 100,000-case lexer fuzzer; explicit classical/non-quantum labels on Moonlab/QGTL/QRNG |
| Responsible Disclosure Boundary | **Private vs. Public Repo Separation** | Accidental leak of weaponized upstream bypass payloads or credentials | Private GHSA draft kept strictly outside this Git repo; enforced by `test_zero_private_security_payload_leak` + `H0151`–`H0165` + CI `gitleaks` scan |
| Publication & Data Integrity | **Scholarly Evidence Integrity** | Metric drift between JSON/README/PDF, fabricated DOIs | Automated cross-doc parity (`H0941`–`H0960`), verbatim `#print axioms` drift check, 11/11 live Crossref DOI verification, `SHA256SUMS` & `data/MANIFEST.sha256` |

## Explicit Non-Goals

- This repository does not execute automated attacks, proof-of-concept submissions, or fuzzing against live third-party websites (`lefttosolve.com`, `wiki.lefttosolve.com`, or GitHub). All corpus analysis was strictly read-only and offline.
