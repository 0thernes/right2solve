# LIMITATIONS.md — Honest Scope and Verification Boundaries

1. **Parent Open AME Existence Conjectures Remain Open:**
   Our Lean 4.33.1 proofs in `lean-bridge/` discharge all four currently unsolved `OpenQuantumProblem35.*.R1.H2` structural sufficiency steps (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`). They do **not** construct or rule out the open physical states `AME(10,6)`, `AME(11,3)`, `AME(8,6)`, or `AME(11,6)` (whose `H1` leaves remain open).
2. **Classical Simulation & Mixer Boundary:**
   `Moonlab` (`stack/ame_moonlab.cjs`), `QGTL` (`stack/ame_qgtl.c`), `QRNG` (`stack/ame_qrng.c`), and `Eshkol` (`eshkol/lts_errata_verify.esk`) execute strictly on a classical CPU and are **strictly outside the Lean formal proof trust base**. No physical quantum hardware is used, and the QRNG mixer is a deterministic 64-bit classical PRNG (`seed = 2026`), not quantum randomness.
3. **Commit-Pinned Audit Snapshot:**
   All Left to Solve counts are pinned to `lefttosolve2/open-math-agents` commit `9db35619ffed296f7d6feac02667428f597e31d8` (2026-12-06) and concurrent snapshots of `lefttosolve.com` and `wiki.lefttosolve.com`. Upstream updates after that commit may remediate web/wiki bugs or merge repairs.
4. **`lean4lean` v4.35.0 `.olean` Header Incompatibility:**
   The locally installed `lean4lean` binary predates Lean 4.35.0 `module` `.olean` headers and exits with `incompatible header`. Multi-kernel checking therefore uses the 6 compatible independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`).
5. **Working Preprint Status:**
   `dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf` is a working preprint and has **not** undergone external peer review.
6. **Responsible Disclosure Withholding:**
   Concrete exploit recipes and patches for `lefttosolve2/open-math-agents` submission scripts are withheld from this public repository per LTS `SECURITY.md` for private GitHub Security Advisory disclosure.
