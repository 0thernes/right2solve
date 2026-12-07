# Configuration & Environment Guide

This repository requires **zero API keys, zero network credentials, and zero `.env` secrets** for local verification.

## Pinned Toolchains & Environment Variables

| Component | Tested Version | Configuration Source |
|-----------|----------------|----------------------|
| Zero-Mathlib Lean Core | `leanprover/lean4:v4.35.0` | `lean/lean-toolchain`, `lean/lakefile.toml` |
| Mathlib + `FormalConjectures` Bridge | `leanprover/lean4:v4.33.1` | `scripts/verify_mathlib_bridge.py` (`FC_ROOT` / `LEAN433`) |
| Safe Rust Oracle | `rustc 1.94.1` / `cargo` | `rust/Cargo.toml`, `rust/Cargo.lock` |
| Zig / ISO C11 / C++20 / x86-64 ASM | `zig 0.17.0` (`zig cc`, `zig c++`) | `scripts/run_polyglot_stack.py` |
| Moonlab WASM Runtime | `Node.js v25.8.2` | `third_party/moonlab/`, `stack/ame_moonlab.cjs` |
| Eshkol Functional Runtime | `eshkol-run v1.3.6-evolve` | `eshkol/lts_errata_verify.esk` |
| Python Verification & Tests | Python `3.9` (`pytest`, `hypothesis`, `matplotlib`, `jsonschema`) + Python `3.13` | `pyproject.toml` |
| AMS-LaTeX Typesetter | `tectonic 0.17.0` | `paper/main.tex` |

## Windows Shell Notes

1. **Bracketed Paths:** If checked out under a path containing `[...]`, always pass `-LiteralPath` to PowerShell file cmdlets.
2. **Multi-Python Isolation:** When invoking Python 3.9 subprocesses (`pytest`, `jsonschema`) from a `uv`-managed Python 3.13 interpreter, `scripts/verify_all.py` and `scripts/harden_3x1000.py` automatically strip `PYTHON*` environment variables (`PYTHONHOME`, `PYTHONPATH`) to prevent stdlib cross-contamination.
3. **Windows PATH Resolution:** `scripts/run_polyglot_stack.py` merges Windows User and Machine `PATH` entries dynamically via `winreg` when launched from a trimmed IDE shell.
