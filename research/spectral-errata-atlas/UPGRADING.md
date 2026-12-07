<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Upgrading and Deprecation Policy

- `lts-spectral-errata-atlas` adheres to Semantic Versioning (`VERSION`).
- `v1.0.0` is the initial frozen publication release pinned to upstream `lefttosolve2/open-math-agents` commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` and Lean toolchain `leanprover/lean4:v4.35.0`.
- All future theorem additions in `v1.x` will preserve existing declaration names and types in `LtsSpectralAtlas`, `PalomarChallenge.lean`, and `PalomarSolution.lean`. Breaking signature changes require a major version bump (`v2.0.0`) with migration notes documented here.
