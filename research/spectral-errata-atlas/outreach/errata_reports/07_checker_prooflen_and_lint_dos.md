<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Checker: `tools/prooflen.py` omits delimited identifiers & char literals (unbounded length spoofing) and fails to invalidate `open_review.json` on golf overwrites

- **Target file:** `tools/prooflen.py` (lines 11–28), verified live on `main` commit `8e9ac947215e00226b15e94580f11cb70a5342a5` (2026-12-07)
- **Wild exploitation check:** Scanning all `71,343` merged files in `proofs/` and `reductions/` confirms **zero** wild exploits on `main`.

## Finding 1: `tools/prooflen.py` omits delimited identifiers (`«...»`) and character literals (`'...'`)

- In `tools/prooflen.py` (`strip`, lines 11–26), the lexer handles `/-`, `-/`, `--`, and double-quoted strings `"..."`, while omitting Lean 4 French-guillemet delimited identifiers (`«...»`) and single-quoted character literals (`'...'`).
- Consequently, a valid Lean 4 delimited identifier containing comment tokens causes `strip()` to enter block-comment mode and discard all subsequent code, allowing an arbitrarily long proof (`N + 3` active tokens) to report an active length of `1` and overwrite a genuinely shorter proof on `main`.
- **Machine-checked formal proof:** `Link6_LexerSoundness.lean` in `https://github.com/0thernes/right2solve` (`research/spectral-errata-atlas/lean/LtsSpectralAtlas/Link6_LexerSoundness.lean`) formally proves unbounded length spoofing (`prooflenNoDelimLen(spoofStream N) = 1` vs. active length `N + 3`) and universal idempotence (`complete_strip_idempotent`) of a 6-state reference stripper.

## Finding 2: Post-review golf overwrites do not invalidate `content/open_review.json`

When `tools/prooflen.py` replaces an existing proof on `main`, the existing `confirmed` record in `content/open_review.json` is left untouched even when the new proof uses a degenerate edge-case witness that contradicts the review note. We verified **three confirmed degenerate regressions** (`mo-107437`, `mo-217457`, `oeis-a357127`) plus **three non-degenerate review-to-main drifts** (`mo-463783`, `mo-381970`, `oeis-a071622`) live on `main`.

## Minimal Defensive Patch (`tools/prooflen.py`)

```diff
--- a/tools/prooflen.py
+++ b/tools/prooflen.py
@@ -11,17 +11,33 @@ MIN_RATIO, MIN_CHARS = 0.95, 20
 def strip(src: str, *, keep_whitespace: bool = False) -> str:
     out, i, depth, n = [], 0, 0, len(src)
     while i < n:
-        if src.startswith("/-", i):
-            depth += 1; i += 2; continue
         if depth:
-            if src.startswith("-/", i): depth -= 1; i += 2
+            if src.startswith("/-", i): depth += 1; i += 2
+            elif src.startswith("-/", i): depth -= 1; i += 2
             else: i += 1
             continue
+        if src.startswith("/-", i):
+            depth += 1; i += 2; continue
         if src.startswith("--", i):
             j = src.find("\n", i); i = n if j < 0 else j; continue
         if src[i] == '"':
             j = i + 1
             while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
             out.append(src[i:j + 1]); i = j + 1; continue
+        if src[i] == "\u00ab":
+            j = src.find("\u00bb", i + 1)
+            end = n if j < 0 else j + 1
+            out.append(src[i:end]); i = end; continue
+        if src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
+            if i + 2 < n and src[i + 1] == "\\":
+                j = i + 2
+                while j < n and src[j] != "'" and src[j] != "\n": j += 1
+                if j < n and src[j] == "'":
+                    out.append(src[i:j + 1]); i = j + 1; continue
+            elif i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
+                out.append(src[i:i + 3]); i = i + 3; continue
         out.append(src[i]); i += 1
     code = "".join(out)
     return code if keep_whitespace else re.sub(r"\s+", "", code)
```

*(Note: Pre-compile security hardening findings for `tools/lint.py` are being submitted strictly privately via GitHub's Security Advisory tab per `SECURITY.md`.)*
