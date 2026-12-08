# Review: Wave-7 arXiv Body-Lemma Bundle (`arxiv-2506.23498`, `arxiv-2503.06459`, `arxiv-2003.01415`, `arxiv-1909.05456`)

> **Status:** Staged polite non-PR `Review report` drafts (to be filed as separate per-ID issues via `https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml`). Never auto-posted.

- **Reporter:** Alexander Stephen Donahue (`@0thernes`, ORCID `0009-0006-8168-9648`)
- **Total Audited Pending Exposure:** `233` pts (`60 + 60 + 57 + 56`)

## Per-Target Findings (Already Proved in Source Paper Body/Appendix)

1. **`arxiv-2506.23498`** (`kaceymon`, 60 pts, pending) — `issue`: Formalizes `lem:warmup2`, an already-proved warmup lemma in the paper body rather than an open conjecture. Should be reclassified as `known` (not open).
2. **`arxiv-2503.06459`** (`yhay81`, 60 pts, pending) — `issue`: Formalizes `Lemma C.4`, an already-proved appendix lemma in the source paper rather than an open conjecture. Should be reclassified as `known`.
3. **`arxiv-2003.01415`** (`kaceymon`, 57 pts, pending) — `bug`: Formalizes `Appendix A.2 Prop 1` (already proved in the source paper) AND relies on Lean degenerate defaults (`integral_undef` + `Real.log_zero`) rather than genuine analytic hypotheses.
4. **`arxiv-1909.05456`** (`kaceymon`, 56 pts, pending) — `issue`: Formalizes `Lemma 1.16`, an already-proved introductory lemma in the source paper rather than an open conjecture. Should be reclassified as `known`.
