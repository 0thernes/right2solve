# Operations, Archival & Offsite Mirroring (`docs/operations.md`)

## 1. Local Canonical Storage
- Primary development copy lives on ReFS Dev Drive `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\lts-epistemic-collapse-frontier\`.
- All PowerShell commands operating on bracketed Windows paths MUST pass `-LiteralPath`.

## 2. Offsite Repository Mirror & Git Bundle Backup
Maintain at least two independent offsite copies plus an offline portable git bundle:

```bash
# 1. Create a verified single-file offline git bundle (full main branch history)
git bundle create ../lts-epistemic-collapse-frontier-v1.0.0.bundle --all
git bundle verify ../lts-epistemic-collapse-frontier-v1.0.0.bundle

# 2. Push canonical Right2Solve repository under 0thernes (no separate GitHub user)
git remote add origin https://github.com/0thernes/Right2Solve.git
git push origin main --tags
```

## 3. Immutable Scholarly Archival
1. **Master Research Archive Registration:** Register the frozen PDF (`dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf`), clean-room tarball (`dist/arxiv_submission.tar.gz`), pinned git commit SHA, and `CHECKSUMS.sha256` inside `0thernes-research-archive`.
2. **Software Heritage (SWHID):** Submit the public GitHub repository URL to `https://archive.softwareheritage.org/save/` immediately after pushing `v1.0.0`.
3. **Zenodo Deposition:** Upload the release archive using `.zenodo.json` metadata; never fabricate a DOI prior to live Zenodo minting.
4. **RFC 3161 Timestamping:** Re-run `python scripts/generate_checksums_and_tsa.py` on any release cut to update `data/MANIFEST.sha256`, `CHECKSUMS.sha256`, and `CHECKSUMS.sha256.tsr`.
