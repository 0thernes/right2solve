<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Audit & Verification Protocol Pre-Registration (`docs/preregistration.md`)

This protocol documents the fixed audit criteria, calibration controls, and pass/fail thresholds defined prior to executing our forensic scan and formal verification suite:

1. **Zero-False-Positive Calibration Rule:** Every candidate LTS erratum MUST be checked against its literal MathOverflow question, `statements/<id>.lean`, `proofs/<id>.lean`, and `content/open_review.json`. Submissions that appear short or unusual yet remain mathematically sound (specifically `mo-172684` and `mo-196390`) MUST be retained explicitly as negative controls ("Valid — not an erratum").
2. **Exact-Count Rule (Build Standard R6):** Corpus counts (`110,151` Lean files, `3,099` `open_review.json` entries, `0` wild exploits) are never sampled or extrapolated; every file in the commit-pinned snapshot (`c9fb3b6d`) is scanned deterministically.
3. **Formal Acceptance Threshold (Layer 1):** `0` `sorry`, `0` `Classical.choice`, `0` forbidden axioms across all `38` `VerifyAxioms.lean` declarations, `22/22` byte-identical Palomar signature matches, `6/6` independent Lean kernel passes, and `2/2` live negative tamper detections.
4. **Computational Acceptance Threshold (Layer 2 & Layer 3):** Exact bit-for-bit 5-way FNV-1a64 parity across all 5 native engines (`0` disagreements across `231,592` symmetric matrices and `4,096` digraphs); `0` failures across `120,000` deterministic mixer trials; Moonlab/QGTL `float64` residuals $< 10^{-7}$ (tagged `numerical_approximation`).
5. **Security Embargo Rule:** Any discovered third-party pre-compile exploit payload MUST be withheld strictly from all public files, git commits, PDFs, and mirrors per upstream `SECURITY.md`.
