---
target_repo: lefttosolve2/open-math-agents
template: ""
labels: []
title: "Frontier API & Review Ledger Integrity: 22 live openNeeded=0 unsolved problems (incl. P!=NP), mo-172723 cross-ledger contradiction, 129 path leaks"
problem: "wiki.lefttosolve.com/api/frontier & open_review.json"
kind: "Site & Ledger Integrity Bug Report (non-PR Issue)"
pr: ""
---

### Summary (Snapshot: 2026-12-06, pinned to `bbb6516520f25cab040f7d79443838f3ec29202c`)
Full reproducible audit artifacts are published in `https://github.com/0thernes/right2solve` (`research/chebyshev-erdos-errata/data/lts_forensic_audit_summary.json` and `research/chebyshev-erdos-errata/lean/LtsChebyshevErdos/VerifierSoundness.lean`):

1. **22 Live Unsolved Problems Reporting `openNeeded = 0` on `https://wiki.lefttosolve.com/api/frontier`:**
   - Includes `ComplexityTheory.P_ne_NP`, `Erdos101.erdos_101`, `Erdos20.erdos_20`, `SumnerUniversalTournamentConjecture.sumner_conjecture`, `FlintCooksonHills.cookson_hills_series_converges`, `wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum`, `mo-499750`, `erdos-558`, `oeis-a094960`, `oeis-a239622`, plus 12 additional entries recorded verbatim in `lts_forensic_audit_summary.json`.
   - Formalized invariant in `VerifierSoundness.lean` (`soundOpenNeeded_eq_zero_iff`): `openNeeded = 0` must hold if and only if every required branch in the reduction tree is closed and verified.
2. **Same-Day Cross-Ledger Status Contradiction (`mo-172723`, dated `2026-12-02`):**
   - `open_review.json` lists `mo-172723` under **`flagged`**; `community_review.json` lists `mo-172723` under **`checked`**.
   - Suggested CI invariant: `assert not (set(open_review["flagged"]) & set(community_review["checked"]))`.
3. **129 Local Filesystem Path Leaks in Public `open_review.json`:**
   - Deterministic scan finds **129** matches of `/home/user/` or `/tmp/claude-0/` embedded in public review notes. Sanitizing local runner paths before publishing `open_review.json` resolves this cleanly.
4. **Corpus Defect & Known-Result Baseline (`open_review.json`, 9,835 unique entries):**
   - Overall flagged or already-known: **6,736 / 9,835 (68.49%)**; non-OEIS aggregate: **2,812 / 3,192 (88.10%)** (Wikipedia 100.00%, Erdős 94.30%, arXiv 94.11%, OPG 90.72%, MSE 89.71%, MO 85.86%).
