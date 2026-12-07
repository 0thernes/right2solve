<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# ADR 0002: Coordinated Private Disclosure Embargo for Upstream `tools/lint.py` Lexer Finding

- **Status:** Accepted (2026-12-06)
- **Context:** During the December 6, 2026 forensic audit of `lefttosolve2/open-math-agents` (commit `c9fb3b6d`), we verified `0` wild exploits across all `71,343` merged proof and reduction files, while identifying a pre-compile character-literal lexical-mode desynchronization in upstream `tools/lint.py`. Upstream `SECURITY.md` requests private disclosure of security findings prior to public release.
- **Decision:**
  1. Keep all concrete exploit strings, PoC snippets, and private patch notes strictly outside this public repository and outside all public archival mirrors (`I:\` drives, git bundles, arXiv tarballs).
  2. Publish only the abstract six-state automaton soundness theory in `lean/LtsSpectralAtlas/Link6_LexerSoundness.lean` and `paper/main.tex` (Section 8).
  3. Enforce the embargo automatically via `tests/test_all.py::test_no_embargoed_live_exploit_committed_in_public_repo`.
- **Consequences:** Protects upstream maintainers from zero-day weaponization while preserving complete scientific rigor and formal soundness proofs in the public record.
