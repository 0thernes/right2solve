<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations, Threats to Validity, and Real-vs-Metaphor Boundaries

## Scope Boundaries (What We Proved vs. What We Did Not)
1. **Treewidth `k = 0` vs. `k >= 1`:** Our constructive zero-Mathlib Lean 4.35.0 proof of Order-Invariant FO Collapse (`order_invariant_collapse_tw0`) holds for **all** color counts `c`, **all** quantifier ranks `q`, **all** finite sizes `m`, and **all** strict linear orders on treewidth `k = 0` (finite colored edgeless graphs) — the exact regime attacked by LTS's false disproof. Formalizing general bounded treewidth `k >= 1` (Benedikt--Segoufin 2009) in zero-Mathlib Lean 4 remains future work.
2. **Zero-Mathlib Structural Mirrors (E1--E5):** Rather than pinning Mathlib (~2 GB build), E1--E5 formalize exact minimal structural mirrors of the defective definitions in `open-math-agents` commit `c9fb3b6d83a4`. Exact line-by-line fidelity mappings to the upstream files and SHA-256 hashes are audited in `docs/STATEMENT_FIDELITY.md` and `data/errata_e1_e7_manifest.json`.
3. **No Grand Open-Problem Retirement Claimed:** This repository claims **0** retirements of classical unsolved open problems from the broader mathematical literature. Its contributions are (i) cryptographically verified errata E1--E7 against pinned LeftToSolve artifacts, and (ii) a constructive zero-Mathlib Lean 4.35.0 proof and executable compiler for the repaired treewidth-0 order-invariant FO collapse theorem.
4. **Snapshot Temporality:** All LeftToSolve corpus statistics and wiki states are strictly bounded to commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` and live API snapshots captured on December 6, 2026.
5. **Windows Sandbox Limitation for `lake comparator`:** Linux `bubblewrap` (`bwrap`) is unavailable on Windows, so local Windows execution uses `lake comparator --paranoid --inadvisably-no-sandbox`. Full sandboxed `bwrap` execution runs in our Linux GitHub Actions workflow (`.github/workflows/ci.yml`).
6. **Preprint Status:** The manuscript (`dist/Donahue_2026_lts_errata_collapse.pdf`, v1.0.0) has not undergone formal peer review.

## Real vs. Metaphor Audit
- Every mathematical claim in `CLAIMS.md` is literal and verified mechanically; no metaphorical physics or speculative extrapolations appear in code or prose.
- "Six-kernel verification" literally means six distinct typechecking kernel binaries (`lean` default, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`) all executed locally and returning exit code `0`.
- "x86-64 Assembly" literally means hand-written NASM assembly (`ef_kernel_win64.asm` / `ef_kernel_sysv64.asm`) assembled with `nasm`, linked into `c_oracle`, and differentially tested across 30,000 cases against reference C11.
