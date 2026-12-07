<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Security Policy and Coordinated Disclosure

## Reporting Vulnerabilities in This Repository
If you discover a soundness bug, verifier bypass, or security issue in `lts-spectral-errata-atlas`, please report it privately to:

- **Contact:** Alexander Stephen Donahue (`0_0@0thernes.art`)
- **Response Target:** Best-effort acknowledgement within 72 hours.

## Coordinated Disclosure Policy for Third-Party Findings
During the December 6, 2026 audit of `lefttosolve2/open-math-agents` (commit `c9fb3b6d`), one pre-compile lexical-mode finding in upstream `tools/lint.py` was identified. In strict adherence to upstream `SECURITY.md` and responsible disclosure norms:

1. **Zero concrete exploit strings** targeting `tools/lint.py` are included anywhere in this public repository, its git history, its preprint PDF, or its archival mirrors.
2. Only the abstract, formal automaton theory proving why omitting character-literal lexing breaks stripper soundness is published (`lean/LtsSpectralAtlas/Link6_LexerSoundness.lean`).
3. A dedicated private advisory dossier with minimal defensive patch and regression test is maintained strictly offline for direct, private delivery to the Left to Solve maintainers.
4. Automated regression test `tests/test_all.py::test_no_embargoed_live_exploit_committed_in_public_repo` verifies that no public file accidentally introduces any embargoed string.
