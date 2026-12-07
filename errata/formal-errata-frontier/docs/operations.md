<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Operations, Data Integrity, & Offsite Archival Mirror (`docs/operations.md`)

## 1. Local & Offsite Backup / Mirror Strategy
- **Canonical Workspace:** ReFS Dev Drive working copy, committed cleanly on `main` (unsigned per Build Standard R1).
- **Offsite Mirror & Archival Bundle:**
  - Primary remote mirror: `https://github.com/0thernes/lts-formal-errata-frontier`
  - Secondary archival mirror: registered inside `https://github.com/0thernes/0thernes-research-archive` with frozen PDF, pinned commit SHA, SHA-256 checksums, and Software Heritage snapshot (`archive.softwareheritage.org`).
  - Portable offline `git bundle` backup command:
    ```bash
    git bundle create ../lts-formal-errata-frontier-v1.0.0.bundle --all
    ```
  - Independent offline archival packs exported to secondary archival SSD media (`Repo Checklist` and `White Papers` release bundles).

## 2. Dataset & Artifact Versioning
- All forensic inputs are immutable and SHA-256-indexed in `data/MANIFEST.sha256` and `data/lts_evidence/errata_corpus.json`.
- Frozen release binaries/PDFs/tarballs are SHA-256-indexed in `CHECKSUMS.sha256` and `MANIFEST.sha256`.
- No database migrations or live credentials are required for verification.
