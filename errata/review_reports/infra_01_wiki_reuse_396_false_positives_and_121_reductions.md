<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue (@0thernes) -->

### Problem
Across all `1,036` reuse candidates fetched from `https://wiki.lefttosolve.com/api/reuse?state=all` (`1,030` Lean files fetched, OMA commit `bbebac78` / `9db35619`), two systemic indexing bugs produce **396 / 1,036 (38.22%) proven false positives** and collapse **18 / 22 (81.82%)** of the headline `openNeeded = 0` ready frontier:
1. **Fixed-prefix signature truncation (~950 chars): `353 / 1,036` collisions** (`344` past char 950, `9` under char 950, `71` colliding distinct hypotheses inside the same file, `350` marked `ok=true`). On live OMA HEAD (`9db35619`), **`121 / 121` (100.0%)** of all `reductions/*.lean` files exceed 950 characters.
2. **Unqualified-identifier namespace capture: `43 / 73` same-body cross-import collisions** (e.g. `oeis-a336431` <-> `oeis-a395523`, `oeis-a217494/a217498/a217621` <-> `oeis-a217500`).

### Measured impact
11 of 22 `openNeeded = 0` headline claims (including `ComplexityTheory.P_ne_NP`, `Erdos20.erdos_20`, `SumnerUniversalTournamentConjecture`, Goldberg-Seymour, and `oeis-a164735` diverging at char 1,086) are truncation false positives; 6 are namespace captures; 1 (`erdos-558`) is flagged.

### Proposed change
Hash the full elaborated Lean kernel `Expr` with zero length cutoff and fully-qualified `(module, decl_name, body_sha256)` references, and verify every reuse edge inside Lean before marking `openNeeded = 0`. Drop-in patch provided in `suites/lts-forensic-soundness-frontier/patches/02_wiki_full_ast_qualified_signature_hash.patch` at https://github.com/0thernes/right2solve.

### Risks
Re-indexing invalidates stale false-positive `openNeeded = 0` entries (desired correction); zero risk to merged Lean proofs.

### Security review
- [x] I understand that my code will be reviewed by a maintainer before any merge, and that security problems are reported privately (SECURITY.md), not here.
