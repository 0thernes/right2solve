# [Security & Verifier Hardening] Transitive `OMA.answer` Guard (V1), `'"'` Char-Literal Lexer Fix (V3), and `open_review.json` Hygiene (E11–E12)

**Target:** Guillaume Baud / `lefttosolve2/open-math-agents` maintainers (private security channel preferred prior to public disclosure)
**Upstream Commits Audited:** `db57a046e3d54f637d35d9d9bae73afc8a145fe0` (2026-12-06 UTC) & live `/api/solved` ledger (2026-12-07T12:29:33Z UTC)
**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`, GitHub/LTS handle `@0thernes`)

---

Hello Guillaume,

First, thank you for building and maintaining `lefttosolve2/open-math-agents` and `wiki.lefttosolve.com`—indexing over 48,900 merged submissions and maintaining an open static verifier is a major contribution to automated theorem proving.

During a systematic static and mathematical audit of commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0` (tested **strictly offline** against a local snapshot of `tools/lint.py`; nothing was submitted to your repository), we found two concrete bugs in `tools/lint.py` plus four related hardening opportunities, and prepared a minimal, tested 66-line unified patch (`patches/lts_verifier_hardening.patch`):

### 1. Live Bypass (`V1`): Helper-Indirection Evades `OMA.answer` Guard (`tools/lint.py` L429–440)
- **Root Cause:** Lines 429–440 scan only the immediate body of `def OMA.answer` for `Classical.choose`, `sInf`, `sSup`, `Nat.find`, placeholder references, and problem-namespace symbols (`top.`).
- **Offline Reproduction:** On `BusyBeaver.BB_6` (and any of the 226/229 `data/placeholders.json` entries not listed in the 3-item `FORMULA_BY_PERSON_ONLY` set), defining a helper such as:
  ```lean
  private noncomputable def helper_bb6 : Nat := sInf {n : Nat | n = BusyBeaver.BB_6.answer}
  noncomputable def OMA.answer : Nat := helper_bb6
  ```
  passes `python3 -I tools/lint.py` with exit code `0` (`"ok": true`). A 2-hop chain (`OMA.answer -> h2 -> h1 -> Classical.choose`) also passes with exit code `0`.
- **Tested Fix:** Our patch builds the transitive call graph of all top-level `def`/`abbrev`/`opaque` declarations reachable from `OMA.answer` and applies all three placeholder/choice/namespace regex guards to their union. We also formalized this soundness separation theorem in Lean 4.35.0 (`LtsErrata.NonDegenerateInsuranceAndVerifier.verifier_body_only_bypass_exists`, `reachesBannedWithin_sound`).

### 2. Lexer Desync (`V3`): Lean 4 Character Literal `'"'` Enters String Mode (`tools/lint.py` L198)
- **Root Cause:** Similar to the `def «/-»` issue fixed on 1 Dec 2026, `strip_comments` checks `s[i] == '"'` before recognizing Lean 4 character literals (`'c'`, `'\"'`, `'\\'`).
- **Offline Reproduction:** On valid Lean 4 code starting `def q : Char := '"' -- " /-`, `strip_comments` treats `"` inside `'"'` as opening a string literal, closes it at the `"` inside the line comment, and then enters a phantom block comment at `/-`, causing subsequent `#eval` and `axiom` lines to be completely stripped before keyword scanning. Currently a separate blanket rule (`no double-quote characters allowed`) still blocks exit 0, so this is a defense-in-depth fragility rather than an unmitigated RCE; however, `#eval` and `axiom` are never reported, and a single benign `'"'` character literal falsely triggers `unterminated string literal`.
- **Tested Fix:** Our patch recognizes `'x'` and `'\x'` character literals before `"` in `strip_comments`. After patching, both `#eval` and `axiom` are detected directly and the false `unterminated string literal` diagnostic disappears.

### 3. Additional Hardening Recommendations (`V2`, `V4`, `V5`, `V6`, `E12`, `E14`)
- **V2 (`lint.py` L418):** Consider data-driving `FORMULA_BY_PERSON_ONLY` (e.g., via `data/placeholders.json` metadata) instead of hardcoding 3 `Erdos142` IDs.
- **V4 (`check.sh` L61, L194):** Consider enabling `autoImplicit = false` for new statements/reductions to prevent silent typo-bound variables.
- **V5 (`prooflen.py` + `open_review.json`):** Pinning `proof_sha256` inside `open_review.json` entries would prevent shortest-proof replacements from silently drifting away from human-reviewed proofs (see our separate review reports for `mo-107437` `#35021`, `mo-217457` `#28432`, and `mo-463783` `#33235`).
- **E12 (`open_review.json` hygiene):** The top-level `"reviewed": "2026-11-28"` field lags behind 3,396 entries dated `2026-11-29`–`2026-12-05`, and 130 `evidence` strings include local workspace paths (`/home/user/...`, `/tmp/claude-0/...`).
- **E14 (Live 2026-12-07 Review Queue Backlog):** Between Dec 5 and Dec 7, `pending` submissions nearly doubled (`+97.69%`, `8,258 -> 16,325`, holding `751,739` of `1,378,986` total points = `54.51%`), bringing non-confirmed-open points to `89.85%`.

Please let me know if you prefer a private patch handoff or GitHub Security Advisory discussion before we publish any public issue referencing `V1`/`V3`. All non-security Lean 4.35.0 proofs (163 theorems across 10 Palomar claims), six-language polyglot oracles, and the 13-page monograph are archived in `https://github.com/0thernes/right2solve` under `research/forensic-errata-frontier/`.

Best regards,
Alexander Stephen Donahue
Independent Researcher, Spokane, WA, USA
ORCID: https://orcid.org/0009-0006-8168-9648
GitHub / LTS: @0thernes
