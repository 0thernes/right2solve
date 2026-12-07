<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Review: `oeis-a357127` — Post-review golf overwrite replaced certified non-degenerate `(35, 61)` witness with the degenerate `a = 1` case `(16, 18)`

- **Problem or step id:** `oeis-a357127` (`https://lefttosolve.com/p/oeis-a357127`, OEIS A357127)
- **Finding:** `An accepted proof only exploits a loophole`
- **Pull request concerned:** `#24312` (verified live on `main` commit `8e9ac947215e00226b15e94580f11cb70a5342a5`, 2026-12-07)

## Evidence

1. **Direct contradiction between `content/open_review.json` and live `proofs/oeis-a357127.lean`:**
   - In `content/open_review.json`, PR `#24312` is marked `confirmed` specifically because it refuted Conjecture 2 via a non-degenerate witness avoiding `a = 1`:
     > *"Disproof of the conjunction 'Conjecture 1 and Conjecture 2'. Conjecture 2 fails with a != 1 (so not via the degenerate a = 1 case): a(35) = a(61) = 97 = 35+61+1, but gcd(1261, 3783) = 1261 = 13*97."*
   - On live `main` (`8e9ac947215e00226b15e94580f11cb70a5342a5`), `proofs/oeis-a357127.lean` has been overwritten by a 10-line golfed proof using **the exact degenerate `a = 1` case** (`n = 16, m = 18`):
     ```lean
     have h16 : a 16 = 1 := by unfold a A081257; decide +kernel
     have h18 : a 18 = 1 := by unfold a A081257; decide +kernel
     have impossible := (h.2 16 18 (by decide) (by decide) (by decide) (h16.trans h18.symm)).2
     norm_num at impossible
     ```
2. **Systemic Pattern:**
   - Alongside `mo-107437` (`C_4` overwritten with `n = 1, A = 0`) and `mo-217457` (random-walk construction overwritten with `X_2 = X_3 = 0`), this is the third confirmed entry where `tools/prooflen.py` shortest-proof replacement replaced a reviewed non-degenerate witness on `main` with a degenerate edge-case witness without invalidating `content/open_review.json`.

## Suggested Fix

1. Restore the non-degenerate `(n = 35, m = 61, a(35) = a(61) = 97)` witness (and add `a n ≠ 1` to Conjecture 2 in `statements/oeis-a357127.lean`, matching Conjecture 1).
2. Prevent shortest-proof golf passes from overwriting `confirmed` entries on `main` without re-review or invalidating the stale `open_review.json` verdict.
3. Full audit context and companion formal proofs are hosted at `https://github.com/0thernes/right2solve` (`research/spectral-errata-atlas/`).
