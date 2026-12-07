# Retroactive Upgrade Prompt for the 10–11 Prior Antigravity Threads & Sub-Repos

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)  
**Scope:** Paste this prompt directly into ANY of your 10–11 earlier LTS audit threads/sub-repos (`formal-errata-sentinel`, `lts-causality-errata-frontier`, `lts-chebyshev-erdos-errata`, `lts-errata-ame-sovereign`, `lts-errata-collapse-suite`, `lts-forensic-errata-frontier`, `lts-forensic-soundness-frontier`, `lts-formal-errata-atlas`, `lts-formal-errata-frontier`, `lts-spectral-errata-atlas`, `lts-toctou-spectral-chain`) to systematically audit, deduplicate, and upgrade them to the exact v1.2.0 / v1.3 / 6-kernel / 16-layer / `Right2Solve` bar established in `lts-epistemic-collapse-frontier`.

---

## Copy-Pasteable Retroactive Upgrade Prompt

```text
/goal

================================================================================
RETROACTIVE WORLD-CLASS UPGRADE PASS (BUILD STANDARD v1.2.0 + PLAYBOOK v1.3 +
6-KERNEL LEAN + 16-LAYER PROVENANCE + RIGHT2SOLVE UNIFICATION)
================================================================================

Target Repository: <INSERT SUB-REPO PATH UNDER Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\...>
Reference Gold Standard:
  Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO\lts-epistemic-collapse-frontier

Perform a complete, evidence-backed 3-cycle retroactive upgrade and hardening pass
on this repository WITHOUT discarding its unique mathematical theorems or duplicating
any target already covered in sibling repos:

1. LEGAL, AFFILIATION & METADATA HYGIENE AUDIT (HARD GATE)
- Grep the ENTIRE repo (code, Lean comments, TeX, BibTeX, JSON, Markdown, outreach)
  for `"0thernes LLC"`, placeholder DOIs, `"CCNY 4.0"`, unverified citations, or stale
  `_old-*` checklist artifacts.
- Enforce exact canonical identity everywhere:
    Author/Copyright: Alexander Stephen Donahue
    Affiliation: Independent Researcher, Spokane, WA, USA
    ORCID: 0009-0006-8168-9648
    Email/Web: 0_0@0thernes.art | https://Right2Solve.com (LTS program) | https://0thernes.art
    Dual License: Apache-2.0 (LICENSE + Apache-2.0 Sec. 4(d) NOTICE) + CC-BY-4.0 (LICENSE-DOCS).
- Verify ZERO Rule R4 violations (delete any Dependabot, Renovate, PR templates, or
  `.github/copilot-instructions.md`) and ZERO Rule R1–R3 friction (no git hooks,
  CI strictly informational).

2. UPGRADE LEAN 4.35.0 VERIFICATION TO FULL 6-KERNEL + ZERO-Classical.choice + TAMPER GATES
- Run `lake build --wfail` (fix every warning and deprecation so warnings == 0).
- Audit `VerifyAxioms.lean` verbatim: eliminate any accidental `Classical.choice`
  from `by_cases`, `simp at h`, or `Nat.lt_of_mul_lt_mul_right` so headline theorems
  sit strictly in `[]` or subset of `[propext, Quot.sound]`, with 0 `sorryAx`.
- Add / verify `scripts/verify_lean_six_kernels.py` running ALL 6 local Lean 4.35.0
  kernels (`lake build --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`,
  `leanexport` -> `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus
  Palomar/Challenge signature parity and >= 3 live negative tamper gates.

3. UPGRADE POLYGLOT / DIFFERENTIAL ORACLES & MUTATION TESTING
- Verify all compiled oracles build with `-Werror` / `RUSTFLAGS="-D warnings"`,
  add UBSan (`-fsanitize=undefined`) + C11 mutation testing (100% mutant kill rate)
  and a shared FNV-1a64 differential consensus digest across all exact engines.
- Explicitly label every classical / quantum-simulator oracle (Moonlab WASM, QGTL,
  QRNG mixer, Eshkol) as strictly OUTSIDE the Lean 4.35.0 formal kernel trust base.

4. UPGRADE WHITE PAPER & 16-LAYER INDEPENDENT RESEARCH PROVENANCE
- Recompile `paper/main.tex` with Tectonic and fix EVERY overfull/underfull hbox
  (target: 0.00 pt warnings), undefined ref/citation (target: 0), and figure DPI (300 DPI).
- Add Page-1 "How to Cite" BibTeX box, running ORCID footers on every page, 37-term
  mathematical disproof classification & Academic Correction Severity Ladder table,
  enabling defensive-publication appendix, explicit "Not peer reviewed" + AI-assistance
  disclosure, and clean-room verified `dist/arxiv_submission.tar.gz`.
- Complete all missing 16-layer & Build Standard v1.2.0 files: `CITATION.cff`,
  `.zenodo.json`, `codemeta.json`, `NOTICE`, `docs/did.json`,
  `docs/scholarly_article.jsonld`, `llms.txt`, `llms-full.txt`, 90-item `repo.yaml`
  validated against `repo-standard.schema.json`, LF-only `CHECKSUMS.sha256`, and
  RFC 3161 timestamp (`CHECKSUMS.sha256.tsr`).

5. UPGRADE OUTREACH & EXPORT `Right2Solve.com` FEED
- Ensure all outreach letters, GitHub review reports, and upstream patches are 100%
  polite, factual, reproducible, and pinned to live upstream commit SHAs.
- Export a normalized `data/right2solve_errata_feed.json` matching the `Right2Solve.com`
  schema so all 12 repos aggregate cleanly into one unified live errata scorecard.

6. RUN 3 FULL HARDENING CYCLES (RULE R7 10-CLASS AUDIT) & COMMIT CLEANLY TO `main`
- Log every finding in `HARDENING_INDEX.md` and `HARDENING_LOG.md` using the exact
  10 Rule R7 classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`,
  `conflict`, `gap`, `hole`, `blindspot`) until 0 unresolved defects remain.
- Run `pytest`, `scripts/Audit-Repo.ps1`, and `scripts/verify_all.py` on the final
  tree, refresh `CHECKSUMS.sha256`, and commit cleanly straight to `main`.
```
