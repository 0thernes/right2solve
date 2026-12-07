# Architecture (`lts-errata-ame-sovereign`)

## System Overview

The repository is structured into four strictly separated verification layers with explicit trust boundaries:

1. **Zero-Mathlib Sovereign Core (`lean/`, Lean 4.35.0):**
   - 10 library modules under `lean/LTSAudit/`, plus `Challenge.lean` (pure zero-`sorry` `Prop` specifications), `Solution.lean`, `PalomarSolution.lean`, and `VerifyAxioms.lean` (95 theorems total).
   - Zero Mathlib dependency, zero `sorry`, zero `native_decide`, zero `grind`, zero custom axioms.
   - Independently re-verified across **6 Lean kernels**: `lean` (`lake build --wfail`), `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified` (58,779 decls), `con-ron --verified` (58,779 decls), and `nanoda_bin` (Rust kernel, 60,254 decls), plus a live negative tamper rejection gate.

2. **Mathlib + `FormalConjectures` Bridge (`lean-bridge/`, Lean 4.33.1):**
   - 8 standalone files compiled directly against upstream `FormalConjectures` (`google-deepmind/formal-conjectures`):
     - 3 files discharging all 4 currently unsolved `OpenQuantumProblem35` `R1.H2` reduction steps (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`).
     - 5 files providing non-degenerate Mathlib repairs for `MO-107437`, `MO-298064`, `OEIS A357127`, `MO-331165`, and `MO-217457`.

3. **Eleven-Engine Classical Polyglot & Quantum Differential Stack (Strictly Outside Lean Trust Base):**
   - Safe Rust (`#![forbid(unsafe_code)]`, `clippy -D warnings`), Zig 0.17 (`ReleaseFast`), ISO C11 (`-Werror -Wconversion -Wshadow` + live `-fsanitize=undefined` UBSan), C11 100k Lexer Fuzzer, C11 Mutation Suite (`6/6` killed), ISO C++20 `constexpr static_assert`, Hand-written x86-64 Win64 ABI Assembly (`asm/ame_w5_kernel.S`), Moonlab v1.2.1 6-qubit WASM classical simulator, unmodified QGTL C11 differential geometry (via exact isometric 2-plane Gram–Schmidt projection into `dim = 2 <= 16`), QRNG C11 deterministic classical mixer twin (bit-exact `first5` match with Moonlab), and Eshkol v1.3.6 live LLVM-JIT (`eshkol-run -r`).

4. **Forensic Corpus Evidence, Publication & Responsible Disclosure Boundary:**
   - Commit-pinned offline evidence (`data/lts_audit_metrics.json`, commit `9db35619ffed296f7d6feac02667428f597e31d8`, 2026-12-06).
   - 11-page AMS-LaTeX working preprint (`paper/main.tex` -> `dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf`) with 4 live-generated Okabe-Ito vector figures and 11/11 live Crossref-verified DOIs.
   - Private security disclosures (linter/placeholder bypass details) are maintained **strictly outside** this public Git repository per upstream `SECURITY.md`, enforced by automated leak tests in `tests/test_all.py` and `scripts/harden_3x1000.py`.
