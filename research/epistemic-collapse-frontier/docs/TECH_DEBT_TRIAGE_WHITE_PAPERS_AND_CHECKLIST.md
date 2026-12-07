# Tech-Debt Triage: `White Papers` & `Repo Checklist` Folders

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)  
**Audit Date:** 2026-12-07  
**Scope:** Complete inventory and deduplication map across `C:\Users\Alexa\Downloads\White Papers`, `C:\Users\Alexa\Downloads\Repo Checklist`, `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\White Papers`, `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\Repo Checklist`, and `I:\White Papers` (verified directly on disk; zero fabricated counts).

---

## 1. Inventory Overview (Measured Exact Counts)

| Directory | Total Files | Total Size | Stale `_old*` Archive Files | Status / Verdict |
|---|---:|---:|---:|---|
| `C:\Users\Alexa\Downloads\Repo Checklist` | `336` | `13.60 MB` | `116` (`_old-2026-11-24`, `_old-v1.0`) | **CANONICAL SOURCE** for `build-standard/` v1.2.0 + `repo-template/`. Archive or delete the 116 `_old*` files. |
| `C:\Users\Alexa\Downloads\White Papers` | `263` | `20.60 MB` | `108` (`_old-2026-11-22`, `_old-2026-11-24`, `_old-2026-11-24-pre-merge`) | **CANONICAL SOURCE** for `DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md` v1.3 + `Gemini Verification Playbook/` v1.3 + 3 exported LTS papers. |
| `I:\White Papers` | `151` | `14.68 MB` | `108` (identical `_old*` mirror) | **STALE SUBSET MIRROR** of `C:\Users\Alexa\Downloads\White Papers` (missing the 3 recent LTS paper subdirs: `Formal Errata Sentinel`, `LTS Formal Errata Frontier`, `LTS Spectral Errata Atlas`). Safe to treat as read-only backup or re-sync from `C:\`. |
| `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\White Papers` | Per-project exports | Clean | `0` | **CLEAN PROJECT ARCHIVE** of exported PDFs/manuscripts (zero `_old*` tech debt). |
| `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\Repo Checklist` | Per-project exports | Clean | `0` | **CLEAN PROJECT ARCHIVE** of repo checklists (zero `_old*` tech debt). |

---

## 2. Canonical Current Files to KEEP & USE (Everything Else Is Superseded)

### A. From `Repo Checklist` -> Use **ONLY** `build-standard/` (v1.2.0) & `repo-template/`
1. **`C:\Users\Alexa\Downloads\Repo Checklist\build-standard\build-standard.md`** — **The Build Standard for LLMs v1.2.0**:
   - 90 auditable items (`A01`–`A45` Engineering + `B01`–`B45` Research/Artifact).
   - 8 Hard Rules (`R1`–`R8`): zero commit/push friction (`R1`–`R3`), zero Dependabot/Renovate/PR-templates/Copilot-instructions (`R4`), zero fabricated metrics/citations/passes (`R5`–`R6`), mandatory 10-class finding taxonomy (`R7`: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`), and rule precedence (`R8`).
2. **`C:\Users\Alexa\Downloads\Repo Checklist\build-standard\build-standard-prompt.md`** — Ready-to-inject agent compliance prompt for v1.2.0.
3. **`C:\Users\Alexa\Downloads\Repo Checklist\build-standard\repo-standard.schema.json`** — JSON Schema validating `repo.yaml` (all 90 items).
4. **`C:\Users\Alexa\Downloads\Repo Checklist\build-standard\audit-checks.tsv`** + **`Audit-Repo.ps1`** + **`audit-repo.sh`** — Automated compliance auditor scripts.
5. **`C:\Users\Alexa\Downloads\Repo Checklist\repo-template\`** — Clean scaffold containing `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `LICENSE`, `LICENSE-DOCS`, `SECURITY.md`, `llms.txt`, `justfile`, and strictly informational `.github/workflows/ci.yml`.
- **IGNORE / ARCHIVE:** All `_old-2026-11-24\*` and `_old-v1.0\*` folders (`116` superseded v1.0/draft files with older item numbering and conflicting pre-v1.2.0 CI/hook rules).

### B. From `White Papers` -> Use **ONLY** v1.3 Merged Playbook + Updated Gemini Verification Playbook
1. **`C:\Users\Alexa\Downloads\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md`** (and its 32-page PDF/A-3u render, v1.3 merged edition, 2026-11-24):
   - **16-Layer Independent Research Provenance Stack**: ORCID + Zenodo DOI + GitHub Release + Software Heritage SWHID + `CITATION.cff` + `codemeta.json` + `.zenodo.json` + `did.json` + `scholarly_article.jsonld` + LF-only `CHECKSUMS.sha256` + RFC 3161 `.tsr` cryptographic timestamp + `llms.txt` + `llms-full.txt` + Apache-2.0 / CC-BY-4.0 dual license + PDF/A-3u + clean-room `arxiv_submission.tar.gz`.
   - **Legal & Affiliation Hygiene:** Never assert an unformed LLC (`"0thernes LLC"`); use `"Alexander Stephen Donahue, Independent Researcher, Spokane, WA, USA"`, ORCID `0009-0006-8168-9648`, with `0thernes` strictly as lab/GitHub handle and `Right2Solve` as the LTS audit handle.
   - **Honest Epistemic Separation:** Strictly separate kernel-checked theorems, classical polyglot/numerical differential oracles, empirical platform audits, and open problems; explicitly state `"Not peer reviewed"` and disclose AI assistance transparently.
2. **`C:\Users\Alexa\Downloads\White Papers\Gemini Verification Playbook\`** (v1.3 edition):
   - Use for the verification-first workflow, live negative tamper testing, and revision checklist.
   - **Caution:** Do **NOT** copy older pre-merge Gemini templates (`_old-2026-11-22`, `_old-2026-11-24`, `_old-2026-11-24-pre-merge`) which lacked the v1.3 provenance layers and contained outdated LaTeX/citation templates.
3. **IGNORE / ARCHIVE:** All `108` files inside `_old-2026-11-22`, `_old-2026-11-24`, and `_old-2026-11-24-pre-merge` on both `C:\` and `I:\`.

---

## 3. Recommended 1-Minute Cleanup (Non-Destructive Archival)

Do **not** delete historical drafts blindly; instead, move all `_old-*` directories into a single cold-storage archive folder outside your active prompt paths (e.g., `I:\_COLD_ARCHIVE_2026_12_07\`) and point every future agent prompt exclusively to:
- `C:\Users\Alexa\Downloads\Repo Checklist\build-standard\` (v1.2.0)
- `C:\Users\Alexa\Downloads\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md` (v1.3)
- `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\lts-epistemic-collapse-frontier\docs\MASTER_ADVERSARIAL_PROMPT_V3_RIGHT2SOLVE.md` (v3.0 Master Prompt)
