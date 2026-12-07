<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Security Policy (`SECURITY.md`)

## Supported Versions
| Version | Supported |
| :--- | :--- |
| `1.0.x` | Yes |

## Scope & Threat Model
This repository consists of deterministic Lean 4.35.0 proof scripts, offline native computational engines (Safe Rust with `#![forbid(unsafe_code)]`, Zig, ISO C11, x86-64 Assembly, C++20, Eshkol), an offline WebAssembly replay runner, and static documentation/LaTeX sources. Standard verification opens no network sockets, processes no personal data, and stores no secrets.

## Reporting a Vulnerability or Integrity Issue
If you discover:
- a memory-safety issue in the native C11, C++20, Assembly, Zig, or vendored C quantum components,
- a proof-integrity bypass or axiom-audit gap in the Lean 4.35.0 six-kernel pipeline or Rust Lean lexer,
- a factual error or misattribution in any audited Left to Solve erratum (`E1`–`E9`),

please contact Alexander Stephen Donahue directly at `0_0@0thernes.art` (ORCID `0009-0006-8168-9648`) or open an issue via `.github/ISSUE_TEMPLATE/`. Please include exact file paths, line numbers, and a minimal reproduction.
