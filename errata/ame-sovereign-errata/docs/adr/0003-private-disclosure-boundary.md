# ADR-0003: Strict Public/Private Responsible-Disclosure Boundary

- **Date:** 2026-12-06
- **Status:** Accepted
- **Author:** Alexander Stephen Donahue

## Context

The offline audit of `lefttosolve2/open-math-agents` (commit `9db35619ffed296f7d6feac02667428f597e31d8`) identified lexical edge cases in `tools/lint.py` / `tools/prooflen.py` alongside `OMA.answer` helper-definition gaps. Upstream `SECURITY.md` explicitly requests private reporting via GitHub Security Advisories prior to public disclosure of exploitable details.

## Decision

1. Place all private security advisory drafts, exact line-pinned vulnerability descriptions, and minimal unified patches in a sibling directory strictly **outside** this public Git repository.
2. In the public repository (`lean/LTSAudit/LeanLexerSoundness.lean`, `c/fuzz_lexer.c`, `paper/main.tex`), present only the abstract, generalized mathematical DFA soundness theorem (`naiveStripAux` vs. `charAwareStripAux`) and defensive verification design without weaponized upstream bypass payloads.
3. Enforce this boundary continuously via `test_zero_private_security_payload_leak` in `tests/test_all.py` and Checks `H0151`–`H0165`, `H0691`–`H0695` in `scripts/harden_3x1000.py`.

## Consequences

- Zero live testing against upstream infrastructure and zero accidental publication of unpatched exploit payloads.
- Automated regression protection guarantees private disclosure artifacts cannot accidentally enter commits.
