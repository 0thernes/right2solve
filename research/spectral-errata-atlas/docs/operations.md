<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Operations, Backups, and Offsite Mirrors (`docs/operations.md`)

## 1. Archival & Backup Topology
- **Primary Development Workspace:** `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\lts-spectral-errata-atlas` (isolated ReFS Dev Drive).
- **Offline Git Bundle:** `dist/lts-spectral-errata-atlas-v1.0.0.bundle` (full git history + tag `v1.0.0` exported via `git bundle create`, verified with `git bundle verify`).
- **Dual Offsite Local SSD Mirrors (`I:\`):**
  - Publication 11+ format archival mirror: `I:\White Papers\LTS Spectral Errata Atlas\`
  - Repository checklist audit mirror: `I:\All GH Repos\Repo Checklist\LTS Spectral Errata Atlas\`
- **Remote GitHub Mirror:** `https://github.com/0thernes/lts-spectral-errata-atlas` (push straight to `main` + plain tag `v1.0.0`, per Rule R1–R2).
- **Cryptographic Integrity:** Root `MANIFEST.sha256` and dataset `data/MANIFEST.sha256` pin SHA-256 digests of every tracked source file, frozen PDF, arXiv bundle, and receipt JSON.

## 2. Recovery / Restoration from Bundle
```bash
git clone dist/lts-spectral-errata-atlas-v1.0.0.bundle lts-spectral-errata-atlas
cd lts-spectral-errata-atlas
git checkout main
python scripts/verify_all.py
```
