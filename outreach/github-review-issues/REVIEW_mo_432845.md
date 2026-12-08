# Review: mo-432845 — Prior art in source comments + PEmpty empty-cover loophole

> **Status:** Staged polite non-PR `Review report` draft for manual submission via `https://github.com/lefttosolve2/open-math-agents/issues/new?template=review-report.yml`. Never auto-posted.

- **Problem ID:** `mo-432845` (45 pts, pending `disproof`)
- **Finding Category:** Already settled in source comments + degenerate empty-cover loophole (`conflict`)
- **Reporter:** Alexander Stephen Donahue (`@0thernes`, ORCID `0009-0006-8168-9648`)

## Evidence Summary

1. **Prior Art:** The underlying MathOverflow question (MO 432845) was already answered in the source thread comments (David Roberts / Zhen Lin).
2. **Empty-Cover Degeneracy:** Formalizing the disproof via an empty cover (`PEmpty`) of `PUnit` exploits a vacuous empty covering family (`LtsWave7.GrothendieckCoverErratum.mo432845_empty_cover_vacuity`, zero axioms).
3. **Genuine Non-Empty Constructive Replacement (6/6 independent kernels, zero axioms):**
   - `surjective_contains_id`, `surjective_stable_under_pullback`, `surjective_stable_under_comp`: Constructive Grothendieck topology axioms for finite jointly-surjective covers.
   - `robertsBoolCover_surjective` & `roberts_bool_cover_no_singleton_refinement`: David Roberts's genuine non-empty 2-arrow cover `{const false, const true} : Unit → Bool` is jointly surjective and admits **zero** singleton surjective refinements (cross-checked in Safe Rust & Python, including all 729 endomap pairs on `Fin 3`: 540 jointly surjective 2-covers, 252 non-singleton-refinable).
