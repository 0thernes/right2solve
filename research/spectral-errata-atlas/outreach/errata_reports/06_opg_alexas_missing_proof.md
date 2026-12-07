<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `opg-alexas-conjecture-on-primality` — Confirmed entry missing `proofs/opg-alexas-conjecture-on-primality.lean` on `main` (HTTP 404)

- **Problem or step id:** `opg-alexas-conjecture-on-primality` (`https://lefttosolve.com/p/opg-alexas-conjecture-on-primality`)
- **Finding:** `An accepted proof only exploits a loophole` (broken repository artifact / missing proof file)
- **Pull request concerned:** N/A (snapshot commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, 2026-12-06)

## Evidence

1. Across all `3,099` confirmed entries in `content/open_review.json` at commit `c9fb3b6d83a450096f4325113516a49ad83bf59a`, `3,098` have a matching file in `proofs/<id>.lean`.
2. `opg-alexas-conjecture-on-primality` is the **unique** confirmed entry (`3,098 / 3,099`) whose `proofs/opg-alexas-conjecture-on-primality.lean` is absent on `main` (returning HTTP 404 on GitHub), while only `reductions/opg-alexas-conjecture-on-primality.R1.lean` exists in the tree.

## Suggested Fix

Either restore the missing `proofs/opg-alexas-conjecture-on-primality.lean` file (if it was inadvertently deleted or moved during a reduction migration) or update its entry in `content/open_review.json` so `confirmed` metadata matches the files present on `main` (and add a CI sanity check verifying every `confirmed` ID in `content/open_review.json` resolves to an existing Lean file).
