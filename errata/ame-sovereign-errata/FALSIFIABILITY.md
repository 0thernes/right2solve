# FALSIFIABILITY.md — How Every Claim Could Be Refuted

Every theorem, audit measurement, and computational check in `lts-errata-ame-sovereign` has an explicit falsification condition:

1. **Zero-Mathlib Lean 4.35.0 Proofs (`lean/LTSAudit/`):**
   - **Falsification:** Any failure in `lake build --wfail`, any non-standard axiom in `lean/VerifyAxioms.lean`, any rejection by any of the 6 independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`), or failure of the live negative tamper gate to reject a mutated theorem (`all20Cuts.length = 19`).
2. **Lean 4.33.1 Mathlib + `FormalConjectures` Bridge (`lean-bridge/`):**
   - **Falsification:** Any compilation error, `sorryAx`, `Lean.ofReduceBool`, or statement-signature mismatch against upstream `FormalConjectures.OpenQuantumProblems.35` or `lefttosolve2/open-math-agents` commit `9db35619`.
3. **Polyglot & Quantum Differential Stack (11 Engines):**
   - **Falsification:** Any disagreement across Safe Rust, Zig, ISO C11, C++20 `constexpr`, x86-64 Assembly, Moonlab WASM, QGTL C11, QRNG C11, Eshkol JIT, and Python on:
     - `M(C_4) v = i v` or the cycle phase transition boundary at `n = 4`;
     - `|S_0(F_p, 2, 1)| = 0 < p + 1 = |S_1(F_p, 2, 1)|` for primes `p ≡ 3 (mod 4)`;
     - `206` non-degenerate OEIS A357127 Conjecture 2 counterexamples for `n <= 5000` (minimal `(35, 61)`, `gcd = 1261`);
     - exact period-3 `MO-217457` determinants `D_1 = [1, 16, 10, ...]`, `D_2 = [-7, -1, -16, -10, ...]`;
     - `20/20` maximally mixed cuts and `693/693` vanishing Paulis for `|W_5>`, or `71/512` tampered purity;
     - `171/171` orthogonal Knill–Laflamme rays and `g_{tt} = 1/4` in QGTL;
     - bit-exact `first5` mixer agreement between C11 `ame_qrng.c` and JS `ame_moonlab.cjs`;
     - `6/6` (100%) mutant kill rate in `c/c_mutate.py`;
     - `0/100,000` failures for `char_aware_strip` in `c/fuzz_lexer.c`.
4. **Three-Site LTS Forensic Audit (`data/lts_audit_metrics.json`):**
   - **Falsification:** Checkout `github.com/lefttosolve2/open-math-agents` at commit `9db35619ffed296f7d6feac02667428f597e31d8` and re-run `scripts/analyze_lts_evidence.py`; any count discrepancy refutes the audit table.
5. **Literature Citations (`paper/refs.bib`):**
   - **Falsification:** Run `scripts/verify_bib_crossref.py`; any HTTP error or metadata mismatch against `https://api.crossref.org/works/` refutes the bibliography.
