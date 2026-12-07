<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Threat Model (`docs/threat-model.md`)

## Assets Protected
1. **Formal Proof Integrity:** Ensuring zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero custom axioms, and zero statement/proof drift between `PalomarChallenge.lean` and `PalomarSolution.lean`.
2. **Forensic Evidence Integrity:** Ensuring the 20 verbatim Lean fixtures from `lefttosolve2/open-math-agents@bbebac78` match their cryptographic SHA-256 digests (`data/lts_evidence/errata_corpus.json` and `data/MANIFEST.sha256`).
3. **Host Safety of Native Code:** Preventing undefined behavior or memory corruption in C11, C++20, Assembly, Zig, and vendored MIT C/WASM code.
4. **Outreach Safety:** Preventing accidental automated posting of GitHub issues or emails to external maintainers without explicit human review.

## Threat Mitigations
| Threat | Mitigation |
| :--- | :--- |
| Lean kernel bug or silent axiom leak | Six independent Lean 4.35.0 kernels + `VerifyAxioms.lean` + `nanoda_bin` hard-error on `Classical.choice` + `scripts/check_readme_axioms.py` |
| Parser evasion in `tools/lint.py` (nested comments / guillemets / disguised MP) | Nested-comment & guillemet-aware lexer in both Safe Rust (`#![forbid(unsafe_code)]`) and Python (`scripts/lts_lint_patch.py`), tested by mutation suite |
| Native C/ASM memory or UB defect | Strict `-Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow` + UBSan check in `justfile`/CI + 100k differential parity checks |
| Tampered vendored Moonlab WASM | Hard-coded SHA-256 verification of `moonlab.js` and `moonlab.wasm` prior to instantiation in `scripts/replay_moonlab_wasm.mjs` |
| Unintended external outreach | `outreach/dispatch_gh_issues.ps1` is dry-run by default and requires explicit `-Execute` + live `gh auth status` |
