<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Bug Report: Dead HTTP 404 Proof Link (`proofs/opg-alexas-conjecture-on-primality.lean`)

**Audited date:** 2026-12-06 (OMA commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`)
**Reporter:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`)

## Issue Description
Both `https://lefttosolve.com/papers` and `https://lefttosolve.com/papers/wanted` currently serve a link to:
`https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-alexas-conjecture-on-primality.lean`
which returns **HTTP 404** because that file is absent from `open-math-agents` at commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`.

## Suggested Fix
1. Either restore the missing proof file (if archived on a prior commit) or remove/update the stale entry from the `/papers` and `/papers/wanted` index manifest.
2. Add a lightweight CI link-integrity check verifying that every path published in the site manifest exists in `HEAD`.
