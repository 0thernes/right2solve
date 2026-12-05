# Security Policy

## Reporting a Vulnerability or Integrity Discrepancy

Report suspected security vulnerabilities (XSS/CSP bypass, SSRF, header misconfiguration, supply-chain tampering, SHA-256 discrepancies, or accidental secret exposure) privately via GitHub Security Advisories:

- **GitHub Advisories:** https://github.com/0thernes/right2solve/security/advisories/new
- **Email (RFC 9116 Contact):** `0_0@0thernes.art` (subject prefix `[SECURITY] right2solve`)
- **Maintainer:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)

Please allow up to **72 hours** for initial acknowledgment.

## Supported Versions

| Version | Supported | Notes |
|---|---|---|
| `1.0.x` (`main`) | Yes | Active trunk-based development & production branch |

## Security Posture & Passive Audit Ethics

- **Zero accounts / zero DB / zero cookies / zero third-party analytics:** `right2solve.com` stores no user credentials, issues no session cookies, and runs zero external telemetry scripts.
- **Strictly passive external probes:** Live probes in `scripts/capture_web_forensics.py` and `/api/live-delta` perform **read-only public HTTP GET/HEAD requests** against hardcoded allowlisted URLs with explicit byte caps and timeouts (`5,000 ms`). They never call `/api/desk/` or `/api/verdict`, never fuzz endpoints, and never include weaponized exploit proof-of-concept payloads.
- **Strict secret hygiene:** No raw passwords, tokens, or `.env` files are stored, logged, or committed to this repository.
