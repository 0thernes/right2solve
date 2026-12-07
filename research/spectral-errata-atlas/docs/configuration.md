<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Configuration Reference (`docs/configuration.md`)

All verification pipelines run **100% offline** with zero required environment variables (`requirements-lock.txt` + `lean/lean-toolchain`). Optional overrides documented in `.env.example`:

| Variable | Default | Purpose |
| :--- | :--- | :--- |
| `TECTONIC_BIN` | `tectonic` on `PATH` (or `C:\Users\Alexa\.local\bin\tectonic.exe`) | Path to Tectonic v2 executable for compiling `paper/main.tex` |
| `ESHKOL_BIN` | `Z:\Tools\eshkol\current\bin\eshkol-run.exe` | Optional path to Eshkol AOT native compiler (`eshkol/atlas_verify.esk`) |
| `LEAN_EXTERNAL_KERNELS_DIR` | `C:\Users\Alexa\.local\bin` | Directory containing optional external Rust Lean kernels (`con-leche`, `con-ron`, `nanoda_bin`) |
| `CROSSREF_MAILTO` | `0_0@0thernes.art` | Polite-pool header used strictly when running optional online `scripts/verify_citations.py` |

## Windows Bracket-Safe Path Note
If this repository is checked out inside a path containing square brackets (e.g., `Z:\[Vibe Coded (AI)]\...`), PowerShell scripts MUST pass `-LiteralPath` to file cmdlets (`Test-Path -LiteralPath`, `Get-ChildItem -LiteralPath`, `Set-Location -LiteralPath`). `scripts/Audit-Repo.ps1` has been patched accordingly.
