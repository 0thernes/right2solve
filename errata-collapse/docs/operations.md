<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Operations, Offsite Mirroring, and Archival Backups

## Offsite Repository Mirror & Git Bundle Backup
1. **Primary Remote:** `https://github.com/0thernes/right2solve` (`errata-collapse/` subdirectory; plain tag, no GPG signing per Build Standard R1).
2. **Offline Portable Mirror (`git bundle`):**
   ```bash
   git bundle create lts-errata-collapse-suite-v1.0.0.bundle --all
   git bundle verify lts-errata-collapse-suite-v1.0.0.bundle
   ```
3. **Long-Term Scholarly Archival:**
   - Software Heritage (`archive.softwareheritage.org`) SWHID snapshot upon public push.
   - Zenodo release integration (subject to Zenodo generative-AI depositor policy) or OSF Preprints DOI fallback.
   - Registration in `0thernes-research-archive` after GitHub release tag publication.
