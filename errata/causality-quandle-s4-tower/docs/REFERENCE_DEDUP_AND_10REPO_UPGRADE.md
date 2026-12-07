<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Reference Folder Deduplication & 10-Subrepo Upgrade Roadmap

**Audited:** December 7, 2026 via exact SHA-256 file-by-file verification.

---

## 1. Exact Deduplication of Reference Folders (`C:\Users\Alexa\Downloads` vs `I:\`)

### A. `White Papers` Mirror Audit
- **Paths Compared:** `C:\Users\Alexa\Downloads\White Papers` vs `I:\White Papers`
- **SHA-256 Result:** **263 files, 0 differences — 100% byte-identical mirrors.** Keep ONE canonical location (`I:\White Papers` on SSD) and treat the Downloads copy as a redundant duplicate.
- **Canonical Active Files to Use Going Forward:**
  - `DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md` (**v1.3**, 84,220 bytes, plus 8 generated export formats: `.pdf`, `.docx`, `.html`, `.tex`, `.epub`, `.rst`, `.txt`, `.rtf` — all mirrors of the same `.md` source)
  - `INDEX.md`, `CHANGELOG.md`, `HARDENING_LOG.md`, `LINK_STATUS.tsv`, `MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`, `_source/`
- **Stale Archives & Tech Debt (Ignore / Archive Only):**
  - `_old-2026-11-22/` (20 files — superseded Playbook v1.0)
  - `_old-2026-11-24/` (44 files — superseded Playbook v1.2)
  - `_old-2026-11-24-pre-merge/` (44 files — duplicate pre-merge v1.2)
  - `Gemini Verification Playbook/` (historical predecessor; superseded by Playbook v1.3 wherever they differ)
  - Project drop-ins (`Formal Errata Sentinel/`, `LTS Formal Errata Frontier/`, `LTS Spectral Errata Atlas/` — copied snapshots belonging in their respective Git repositories)

### B. `Repo Checklist` Mirror Audit
- **Paths Compared:** `C:\Users\Alexa\Downloads\Repo Checklist` vs `I:\All GH Repos\Repo Checklist`
- **SHA-256 Result:** **336 files, 0 differences — 100% byte-identical mirrors.** Keep ONE canonical location (`I:\All GH Repos\Repo Checklist` on SSD).
- **Canonical Active Files to Use Going Forward:**
  - `build-standard/` (**Build Standard v1.2.0**, 36 files, including `repo-standard.schema.json`, `Audit-Repo.ps1`, `audit-checks.tsv`, `build-standard.md`)
  - `repo-template/` (**v1.2.0**, 59 scaffold files)
  - `build-standard-pack.zip` (distributable pack)
- **Stale Archives & Tech Debt (Ignore / Archive Only):**
  - `_old-2026-11-24/` (91 files — superseded v1.1)
  - `_old-v1.0/` (25 files — superseded v1.0)
  - Project drop-ins (`LTS Formal Errata Frontier/`, `LTS Spectral Errata Atlas/`)

---

## 2. Audit & Upgrade Roadmap for the 10 Prior Workspace Sub-Repos

Root scanned: `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\`

All 10 prior sub-repos currently have **no Git remote configured** and exhibit heavy target overlap on the same early MathOverflow cluster (`mo-107437`, `mo-298064`, `mo-217457`, `mo-331165`) and early placeholder/vacuity set (`Bost`, `Holyhedron`, `Manin`, `OrderInvariant`). Our new crown-jewel repository **`lts-causality-errata-frontier`** has **0% target overlap** with all 10 prior repositories.

| # | Sub-Repo | Current Scope | Overlap / Tech Debt Diagnosed | Recommended Upgrade Action |
|---|---|---|---|---|
| 1 | `formal-errata-sentinel` | `mo-107437/298064/217457/331165`, lexer | Heavy overlap with #5, #7, #9, #10; single-kernel Lean; no remote | Archive or merge unique lexer checks into consolidated `lts-mo-spectral-errata` |
| 2 | `lts-chebyshev-erdos-errata` | `erdos-142`, `mse-2615963`, Agoh–Giuga, Eden/Strange | Unique number-theory scope; missing 6-kernel verification & `Audit-Repo.ps1` v1.2.0 pass | **Keep & Upgrade:** Add 6-kernel harness (`con-leche`, `con-ron`, `nanoda_bin`), zero-`Classical.choice` check, Build Standard v1.2.0 `repo.yaml` + `Audit-Repo.ps1`, and push to GitHub |
| 3 | `lts-errata-ame-sovereign` | `mo-107437/217457/298064/331165`, `oeis-A357127`, OQP35 AME | Overlaps MO-4; unique `oeis-A357127` & OQP35 AME content | **Keep & Upgrade (AME/OEIS core):** Strip duplicate MO-4 modules, upgrade AME/OEIS to 6-kernel + v1.2.0, add outreach payloads |
| 4 | `lts-errata-collapse-suite` | `Bost`, `FinalState`, `Hilbert12`, `Holyhedron`, `Manin`, `OrderInvariant` | Overlaps #8 on 4/6 modules; unique `FinalState`, `Hilbert12` | Consolidate with #8 into one canonical v1.2.0 vacuity-collapse repo with 6-kernel check |
| 5 | `lts-forensic-errata-frontier` | `mo-107437/298064/217457/331165`, `arxiv-2603.18243` | Overlaps MO-4; unique `arxiv-2603.18243` | Extract `arxiv-2603.18243` erratum + upgrade to v1.2.0 & 6 kernels |
| 6 | `lts-forensic-soundness-frontier` | `mo-474314`, Decimal Kaprekar | Clean unique scope; needs 6-kernel + `Audit-Repo.ps1` v1.2.0 + visual PDF check | **Keep & Upgrade:** Run full 6-kernel harness, v1.2.0 audit, and publish |
| 7 | `lts-formal-errata-atlas` | `mo-107437/298064/217457/331165` | 100% subset of #1/#5/#9/#10 | Supersede/archive once consolidated MO-4 flagship is published |
| 8 | `lts-formal-errata-frontier` | `Bost`, `Holyhedron`, `Manin`, `OrderInvariant`, lint/placeholder | Clean v1.2.0 structure; overlaps #4 | Merge `FinalState` & `Hilbert12` from #4, re-verify on 6 kernels, push to GitHub |
| 9 | `lts-spectral-errata-atlas` | Zhang block matrix, MO-4, lexer | Unique Zhang block-matrix result; overlaps MO-4 | **Keep & Upgrade:** Make canonical home for Zhang block-matrix + MO-4 spectral chain, upgrade to 6 kernels |
| 10 | `lts-toctou-spectral-chain` | MO-4, TOCTOU soundness | Overlaps MO-4; unique TOCTOU formalization | Fold TOCTOU soundness module into #9 or publish as standalone security-focused v1.2.0 note |
| **NEW** | **`lts-causality-errata-frontier`** | **Dec 7 live LTS audit, `arXiv:2509.03544` universal central-by-metabelian no-go + $S_4$ $16^m$ tower, `wp-skewes` triple collapse, `mo-263955` Sierpiński vacuity, `tools/lint.py` L600 DoS + AST patch** | **0% overlap with all 10 prior repos; 6/6 Lean kernels; 9/9 polyglot/companion engines; 0 `Classical.choice`; v1.2.0 + Playbook v1.3 gold standard** | **Reference template for upgrading all active sibling repos above!** |

### Concrete Standardization Checklist for Upgrading Sibling Repos (#2, #3, #6, #8, #9)
1. Copy `scripts/verify_six_kernels.py` (targeted `leanexport` + `con-leche`, `con-ron`, `nanoda_bin` with hard-error zero-`Classical.choice`) into each kept repo.
2. Replace `List.countP_eq_zero`, `Nat.pow_lt_pow_right`, `String.toList`, and non-atomic `omega` calls so `#print axioms` reports strictly `[]` or subset of `[propext, Quot.sound]`.
3. Verify legal author hygiene (`Alexander Stephen Donahue`, `Independent Researcher`, never `"unformed-LLC-entity"`) and dual license (`Apache-2.0` + `CC-BY-4.0`).
4. Run `scripts/Audit-Repo.ps1` to `0` warnings, compile PDF with Tectonic (`0` undefined refs, `0.00 pt` hboxes), visually inspect every PDF page, and create GitHub remotes + Zenodo releases after refreshing `gh auth login`.
