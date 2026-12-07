# Operations, Backup & Offsite Mirror (`docs/operations.md`)

## Archival & Backup Strategy
1. **Self-Contained Offline Git Bundle Backup:**
   ```bash
   git bundle create ../Right2Solve-v1.1.0.bundle --all
   ```
2. **Offsite Repository Mirror & Research Archive:**
   - Primary canonical repository: `https://github.com/0thernes/Right2Solve` (`main` branch, unsigned semver tags `v1.0.0`, `v1.1.0`).
   - Offsite mirror & archival index: `0thernes-research-archive` (pinned submodule commit, frozen PDFs, `CHECKSUMS.sha256`, `MANIFEST.sha256.tsr`) plus Software Heritage (`archive.softwareheritage.org`) snapshot preservation.
3. **Cryptographic Integrity:**
   - LF-only `CHECKSUMS.sha256` == `MANIFEST.sha256` verified by DigiCert RFC 3161 TSA (`MANIFEST.sha256.tsr`) and `openssl ts -verify`.
   - `data/MANIFEST.sha256` and `data/RAW_EVIDENCE_MANIFEST.sha256` lock all derived and raw datasets.
4. **Production Deployment & Rollback (`web/`):**
   - Deploy via `just deploy` (`cd web && npx vercel --prod`); instant one-command rollback via `just rollback` (`cd web && npx vercel rollback`). See [`docs/deploy.md`](deploy.md) and [`docs/runbook.md`](runbook.md).
