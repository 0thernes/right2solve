<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Architecture (`docs/architecture.md`)

`lts-spectral-errata-atlas` is organized around four strictly isolated epistemic layers:

```
Layer 4: Pinned Forensic Audit (Commit c9fb3b6d, Dec 6, 2026)
   └── data/lts_forensic_census_c9fb3b6d.json + outreach/errata_reports/ + outreach/patches/
         │
         ▼
Layer 1: Zero-Mathlib Lean 4.35.0 Formal Core (lean/LtsSpectralAtlas/)
   ├── Core.lean (Gaussian integers Z[i], structural fuel arithmetic)
   ├── Link1_ZhangBlockMatrix.lean (MO #107437)
   ├── Link2_DirectedLaplacian.lean (MO #237999)
   ├── Link3_SymMatrixTraceBias.lean (MO #298064)
   ├── Link4_SolenoidalCurrents.lean (MO #331165)
   ├── Link5_InsuranceDeterminants.lean (MO #217457)
   ├── Link6_LexerSoundness.lean (6-state lexer automaton)
   ├── NonVacuity.lean + AdversarialTests.lean
   └── PalomarChallenge.lean (22 targets) ⇄ PalomarSolution.lean ⇄ VerifyAxioms.lean
         │ (verified across 6 independent Lean kernels + dual tamper tests)
         ▼
Layer 2: Exact Native Polyglot Oracles (5-way bit-exact FNV-1a64 = 70b782493fb2c2c6)
   ├── c/atlas_oracle.c + asm/spectral_kernels.asm (ISO C11 + Win64 x86-64 NASM)
   ├── cpp/spectral_verifier.cpp (ISO C++20, __int128 Bareiss)
   ├── rust/src/main.rs (Safe Rust, #![forbid(unsafe_code)])
   ├── zig/src/main.zig (Zero-dependency Zig 0.17)
   ├── python/lts_oracle.py (Arbitrary-precision Python Fraction)
   └── eshkol/atlas_verify.esk (Eshkol AOT native compiler)
         │
         ▼
Layer 3: Numerical & Randomized Diagnostics (Strictly Outside Formal Trust Base)
   ├── stack/verify_moonlab.mjs + third_party/moonlab/ (MIT, IEEE-754 float64)
   ├── stack/verify_qgtl.c + third_party/qgtl/ (MIT, IEEE-754 float64)
   └── stack/verify_qrng.c + third_party/quantum_rng/ (MIT, deterministic 64-bit mixer)
```

## Module Coupling Rules
- `lean/LtsSpectralAtlas/` has **zero** external package dependencies (`lakefile.toml` imports Lean 4.35.0 core `Init` only).
- `lean/PalomarChallenge.lean` contains intentional `sorry` challenge stubs and is never imported by `LtsSpectralAtlas`, `PalomarSolution`, or `VerifyAxioms`.
- Native polyglot oracles in `c/`, `asm/`, `cpp/`, `rust/`, `zig/`, `python/`, and `eshkol/` are mutually independent implementations of the exact mathematical definitions and never share generated lookup tables; their sole cross-coupling is asserting bit-exact canonical FNV-1a64 digest parity (`70b782493fb2c2c6`).
- Security boundary: zero concrete third-party exploit payloads may enter any public directory (`SECURITY.md`, enforced by `tests/test_all.py`).
