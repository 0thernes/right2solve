<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Technical Erratum Report for `wiki.lefttosolve.com` Reuse Indexer

**To:** Guillaume Baud & `wiki.lefttosolve.com` maintainers
**From:** Alexander Stephen Donahue (Independent Researcher, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
**Audit Date / Pinned Commit:** 2026-12-06 (`open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319`)
**Companion Fix Patch:** `patches/02_wiki_full_ast_qualified_signature_hash.patch`

## Executive Summary
While auditing `https://wiki.lefttosolve.com/api/reuse?state=all` (`1,036` candidate reuse matches across `1,030` fetched Lean reduction files), we identified **two systemic indexing bugs** that together produce **396 / 1,036 (38.22%) proven false positives** across the reuse index and cause **18 / 22 (81.82%)** of the headline `openNeeded = 0` ready-frontier claims to collapse:

### Bug 1: Fixed-Prefix Signature Truncation (~950 Characters) — `353 / 1,036` Collisions
- **Symptom:** The reuse indexer hashes theorem signatures truncated around character 950. Any two theorems sharing an identical preamble/hypothesis prefix beyond that cutoff collide into the same reuse hash.
- **Measured Impact:** `353` candidates match syntactically distinct Lean theorem bodies (`344` diverging strictly past char 950, `9` under char 950, `71` colliding distinct hypotheses inside the **same** Lean file), with `350 / 353` erroneously flagged `ok = true`.
- **Headline Casualties (`11 / 22` of `openNeeded = 0`):** `ComplexityTheory.P_ne_NP`, `Erdos20.erdos_20`, `FlintCooksonHills`, `SumnerUniversalTournamentConjecture`, Goldberg–Seymour, Banach simple Lebesgue spectrum, `Erdos101`, and `oeis-a164735` (where complementary hypotheses `balanced` and `~balanced` agree through char 1,085 and diverge at char 1,086!).

### Bug 2: Unqualified-Identifier Namespace Capture — `43 / 73` Same-Body Cross-Import Collisions
- **Symptom:** Among `73` candidate pairs with identical syntactic theorem bodies across different imports, only `7` depend solely on shared Mathlib constants and `23` share explicit `FormalConjectures` imports; the remaining **`43`** bind completely different local definitions that merely happen to share an unqualified identifier name.
- **Headline Casualties (`6 / 22` of `openNeeded = 0`):** `oeis-a336431` <-> `oeis-a395523`, `oeis-a167161` <- `oeis-a329450`, and `oeis-a217494` / `a217498` / `a217621` <-> `oeis-a217500`.

## Constructive Fix (`patches/02_wiki_full_ast_qualified_signature_hash.patch`)
1. **Never truncate signatures before hashing:** Hash the full elaborated kernel `Expr` (or full canonical AST with zero length cutoff) using SHA-256.
2. **Require fully-qualified constant resolution:** Resolve every constant reference to `(module_name, decl_name, decl_body_sha256)` via Lean's `Environment` so two local definitions sharing an unqualified name never collide.
3. **Require actual kernel check on reuse edges:** Verify `exact <reused_theorem>` inside Lean before marking `openNeeded = 0`.

All raw SHA-256-pinned snapshots (`wiki_reuse_raw_snapshot.json`, `wiki_reuse_audit_full.json`, `wiki_ns_capture_exact.json`) and formal Lean 4 proofs (`SoundnessMetatheory.lean`) are archived at `https://github.com/0thernes/lts-forensic-soundness-frontier`.
