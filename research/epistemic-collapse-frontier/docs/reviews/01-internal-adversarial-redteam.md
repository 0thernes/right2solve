# Internal Adversarial Red-Team Review (`docs/reviews/01-internal-adversarial-redteam.md`)

- **Review Date:** `2026-12-07`
- **Reviewer Role:** Author-led internal adversarial red-team audit (Cycles 1–3).
- **Important Epistemic Disclosure:** This is an **internal** red-team audit performed before release, **NOT** external independent peer review. External review and independent replication remain open.

## Key Adversarial Challenges Tested & Resolved
1. **Challenge: Could any Lean theorem quietly rely on `Classical.choice` via Lean Core lemmas?**
   - *Finding (`error` — resolved):* Initial builds pulled `Classical.choice` through `Nat.add_eq_right`, `Nat.lt_of_mul_lt_mul_right`, `by_cases`, and `omega` on `/ 2` and disjunctions.
   - *Resolution:* Replaced every non-constructive step with decidable matching and custom zero-axiom lemmas (`nat_lt_of_mul_lt_mul_right`), confirmed by `lean/AXIOMS_VERBATIM.txt` (`0 / 38` `Classical.choice`) across all 6 independent kernels.
2. **Challenge: Do the 3 upstream unified-diff patches actually apply cleanly with `git apply --check` against live `703e2bea` files?**
   - *Finding (`bug` — resolved in Cycle 1):* Hand-written hunk counts in `01_lint_char_literal.patch` failed `git apply --check` (`corrupt patch at line 25`).
   - *Resolution:* Regenerated all 3 patches via `difflib.unified_diff` directly from the SHA-256 frozen `703e2bea` snapshots and added a permanent `git apply --check` regression test in `tests/test_falsifiable_claims.py`.
3. **Challenge: Does `CHECKSUMS.sha256` stay valid after `results/tsa_receipt.json` is written?**
   - *Finding (`hole` — resolved in Cycle 1):* `scripts/generate_checksums_and_tsa.py` hashed `results/tsa_receipt.json` before overwriting it with the new timestamp receipt, causing a stale checksum on re-runs.
   - *Resolution:* Excluded `tsa_receipt.json` from `CHECKSUMS.sha256`, generated `data/MANIFEST.sha256` before root hashing, and added a permanent full-tree SHA-256 self-consistency test in `tests/test_falsifiable_claims.py`.
4. **Challenge: Does `repo.yaml` accurately align with `scripts/audit-checks.tsv` under `Audit-Repo.ps1`?**
   - *Finding (`conflict` — resolved in Cycle 1):* Quoted `status: "done"` values and non-canonical `A01`–`B45` mappings caused `Audit-Repo.ps1` to ignore declared manual statuses.
   - *Resolution:* Realigned all 90 items 1:1 with `scripts/audit-checks.tsv`, removed quotes around enum statuses, and supplied genuine missing artifacts (`docs/architecture.md`, `docs/threat-model.md`, `docs/preregistration.md`, `docs/operations.md`, `docs/faq.md`, `docs/glossary.md`, `docs/run-log.md`, `UPGRADING.md`, `.github/ISSUE_TEMPLATE/`, `.github/labels.tsv`, `data/MANIFEST.sha256`) while keeping genuinely inapplicable items honestly marked `n/a`.
5. **Challenge: Could any quantum-analog engine be misread as quantum hardware or inside the Lean trust base?**
   - *Finding (`concern` — verified mitigated):* Checked `README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `docs/architecture.md`, and `paper/main.tex` — all explicitly label Moonlab WASM, QGTL C11, and QRNG C11 as deterministic classical differential checks strictly outside the Lean formal trust base.
