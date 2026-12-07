# Upgrading & Deprecation Policy (`UPGRADING.md`)

## Versioning Contract
This repository follows Semantic Versioning (`MAJOR.MINOR.PATCH`) anchored in `VERSION` (`1.0.0`) and synchronized with `CHANGELOG.md` and `CITATION.cff`.

- **Frozen Historical Snapshots (`data/lts_2026_12_07_snapshot/`):** Never mutated in place. Subsequent upstream audits of newer `open-math-agents` commits will be added under new dated snapshot directories (`data/lts_YYYY_MM_DD_snapshot/`) so v1.0.0 citations and SHA-256 receipts remain permanently reproducible.
- **Lean Formalization Interface (`lean/Challenge.lean`, `lean/PalomarChallenge.lean`):** Existing theorem signatures in v1.0.0 are frozen; breaking signature changes require a `MAJOR` bump (`v2.0.0`).
- **Right2Solve Feed (`data/right2solve_errata_feed.json`):** Additive fields require a `MINOR` bump; renaming or removing keys requires a `MAJOR` bump with one release cycle of deprecation notice.
- **v1.0.0 Baseline:** Initial release; no prior migrations required.
