<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Upgrading and Deprecation Policy

- Semantic Versioning (`VERSION`) governs all public Lean theorem names in `Challenge.lean` and JSON oracle schemas (`engines/*`).
- Any breaking rename of a headline theorem or oracle JSON key increments the MAJOR version and records the migration path in `CHANGELOG.md`.
- Toolchain upgrades (e.g., Lean 4.35.0 -> 4.36+) require full 6-kernel re-verification (`lake comparator --paranoid`) and regeneration of `results/AXIOMS.txt`.
