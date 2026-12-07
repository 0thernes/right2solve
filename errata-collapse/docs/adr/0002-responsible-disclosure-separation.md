<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0002: Strict Separation of Public Mathematical Errata and Private Security Disclosures

- **Date:** 2026-12-06
- **Status:** Accepted

## Context
`lefttosolve2/open-math-agents/SECURITY.md` requests private vulnerability reporting via GitHub's Security tab for verifier/checker soundness exploits while directing mathematical statement-fidelity errata to public review reports.

## Decision
Keep public mathematical errata (E1--E7) and positive theorems in this public repository and monograph, while isolating any verifier soundness PoCs strictly inside `.gitignore`d `PRIVATE_SECURITY_ADVISORY/` (verified via `git check-ignore`).

## Consequences
Zero risk of public exploit leakage prior to upstream patching, full compliance with `SECURITY.md`, and complete public verifiability of all mathematical errata.
