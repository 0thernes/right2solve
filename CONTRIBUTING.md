# Contributing

`0thernes/right2solve` follows **Build Standard v1.2.0** solo-maintainer rules (`R1`–`R9`):

- **Trunk-based direct commits:** All development commits directly to `main` (no pull requests, no feature branches, no git commit hooks, no branch protection, no gating CI checks).
- **Informational CI:** GitHub Actions reports findings after push; failing checks are fixed forward on `main`.
- **Issue-based bug & replication reports:** Independent replications, counterexamples, broken-link reports, security header findings, and statement-fidelity critiques are welcomed via GitHub Issues classified under one of the ten Rule R7 classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot` — see `AGENTS.md`).
- **Epistemic & legal standards:** Zero fabricated numbers (`R6`), zero unformed LLC corporate assertions, Apache-2.0 for code, CC-BY-4.0 for manuscripts/docs/data, and zero secrets committed.

Before committing, run:

```powershell
pwsh -File scripts/Audit-Repo.ps1
```
