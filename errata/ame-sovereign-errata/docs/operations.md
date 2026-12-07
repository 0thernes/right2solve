# Operations, Archival, Backups & Mirroring

## Dataset Versioning & Checksums

- All committed forensic corpus metrics (`data/lts_audit_metrics.json`) are pinned to upstream commit `9db35619ffed296f7d6feac02667428f597e31d8` (2026-12-06) and hashed in `data/MANIFEST.sha256`.
- All frozen release artifacts (`dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf` and `dist/arxiv_submission.tar.gz`) are hashed in root `SHA256SUMS`.
- Verification: `sha256sum -c SHA256SUMS` and `(cd data && sha256sum -c MANIFEST.sha256)`.

## Offsite Repo Mirror & Archival Bundle

To create a portable, verifiable offline backup bundle and archival mirror:

```powershell
git bundle create lts-errata-ame-sovereign-v1.0.0.bundle --all
git bundle verify lts-errata-ame-sovereign-v1.0.0.bundle
```

Recommended archival mirrors once published:
1. Primary Git remote on GitHub (`https://github.com/0thernes/lts-errata-ame-sovereign`, branch `main`, tag `v1.0.0`).
2. Software Heritage snapshot (`https://archive.softwareheritage.org`) of the tagged release commit.
3. Zenodo deposit (metadata pre-authored in `.zenodo.json`) for persistent DOI minting upon publication.
4. Registration of the frozen PDF, pinned commit SHA, and SHA-256 digest in `0thernes-research-archive`.

## Zero-Migration Guarantee

This repository has no database schema or stateful production runtime; upgrades follow semantic versioning in `VERSION`, `CHANGELOG.md`, and `UPGRADING.md`.
