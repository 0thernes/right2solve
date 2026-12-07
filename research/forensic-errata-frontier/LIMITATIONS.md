# Limitations, Scope Boundaries, and Real-vs-Metaphor Accounting (`LIMITATIONS.md`)

This document enforces Build Standard `B41` and Playbook v1.3 epistemic honesty.

## 1. Honest Verification Boundaries

1. **Not Externally Peer Reviewed:** This pillar (`research/forensic-errata-frontier/` inside `0thernes/right2solve`) and its companion 13-page AMS-LaTeX monograph (`dist/Donahue_2026_lts_forensic_errata_frontier.pdf`) constitute an independent research preprint. No external journal peer review or official Left to Solve maintainer sign-off is claimed.
2. **Zero Grand Open Conjectures Retired (`0 / 2,000`):** Our theorems resolve flawed/degenerate refutations and prove complete structural classifications for Bouras OEIS A357127, finite-field matrices (`m = 2`), directed cycles (`C_n`), trinomial Apéry obstructions (`A_{p-1}^{(3)}`), solenoidal 1-jets, insurance recurrences, vacuous mod-3/mod-4 reduction splits, and live ledger conservation. The parent open conjectures (**Odd Perfect Numbers**, **Mersenne-type prime infinitude**, and **joint-limit Hyman Conjecture 3.17**) remain **OPEN**.
3. **Local vs. CI Lean Kernels:**
   - **Verified locally on Windows x64:** Primary Lean `v4.35.0` kernel (`lake build`, 163 theorems, 0 warnings), independent `leanchecker --fresh` replay on `LtsErrata`, `Solution`, and `PalomarSolution`, verbatim `#print axioms` audit, and 4 live negative tamper gates (`scripts/test_lean_tamper.py`).
   - **Configured for Linux CI only (not installed on local Windows host):** Palomar `comparator`, `nanoda_bin`, `con-leche`, and `con-ron` (`.github/workflows/ci.yml`, `scripts/verify_lean_six_kernels.sh`).
4. **Axiom Usage Transparency:** Across all 10 Palomar flagship theorems, `Palomar.main_live_census_2026_12_07` uses **zero axioms (`[]`)**, two (`main_nondegenerate_insurance_refutation`, `main_mod3_vacuity_ring_and_euler1747`) depend strictly on `[propext, Quot.sound]` (zero `Classical.choice`), and the remaining seven depend on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms exist anywhere in the deliverable build.

## 2. Mathematical Scope Limits

- **E03 (`FiniteFieldTraceRank.lean`):** Universal $m = 2$ classification is formally proved for all **prime fields** $\mathbb{F}_p$. Generalizing to prime-power extension fields $\mathbb{F}_{p^k}$ ($k \ge 2$) and proving the universal $m = 3, t = 1$ closed form $|S_0(1,3)| = p^2 - 1 < p^2 = |S_a(1,3)|$ for all odd primes $p$ remain planned future work (currently $m = 3, t = 1$ is kernel-certified for $p = 3, 5$ and verified in Rust through $p = 13$).
- **E04 (`SolenoidalCurrentPDE.lean`):** Formalized via exact algebraic $1$-jets over $\mathbb{Z}$ (cleared denominators) rather than Mathlib's analytic `ContDiff ℝ`; our C++23 oracle independently confirms numerical agreement with classical partial derivatives on a 125-point 3D grid.
- **E09 (`TrinomialAperySupercongruence.lean`):** Our universal all-prime theorem completely characterizes the $n = 1$ case $A_{p-1}^{(3)} \pmod{p^3}$; higher multiples $A_{np-1}^{(3)}$ ($n \ge 2$) and searching for any second odd vanishing prime above $p = 5{,}000$ remain open computational/theoretical extensions.
- **E11 (`patches/lts_verifier_hardening.patch`):** Our regex/declaration-graph patch closes static helper indirection inside a single Lean file (`OMA.answer -> helper -> banned`) and fixes the `'"'` char-literal lexer bug (`V3`), but cannot replace full Lean-elaborator semantic auditing if a future change allows importing user-authored auxiliary modules.
- **E13 (`BourasA357127Resolution.lean`):** Conjecture 1, Conjecture 2's sum identity $a(n) = n+m+1$, and the GCD obstruction divisibility law $d \mid (p^2+3) \land 3 \nmid d$ are proved **universally for all $n \ge 2$**. Characterizing the asymptotic density of non-trivial GCD-obstruction pairs among all equal-value pairs remains an open analytic problem.

## 3. Real-vs-Metaphor & Toolchain Honesty

- **Polyglot Oracles:** All six oracles (safe Rust `#![forbid(unsafe_code)]`, Zig `0.17.0`, ISO C11 + x86-64 NASM assembly `modmul_x64.asm`, C++23, Eshkol `v1.3.6`, and Python exact `Fraction`) perform genuine independent mathematical computation from scratch and cross-check to 0 discrepancies.
- **Quantum / External Libraries (Moonlab, QGTL, QRNG):** Local mirrors of `moonlab`, `quantum_geometric_tensor`, and `quantum_rng` were inspected honestly; `quantum_rng`'s `verify.exe` executes cleanly (`3.62 MB/s`, `7.999997 bits/byte`), but deterministic number-theoretic and algebraic errata require exact deterministic arithmetic rather than quantum-state simulation or random entropy. We intentionally do **not** inject fake quantum stubs or meaningless RNG loops (Rule R6).
- **Outreach Execution State:** `gh auth status` on the local host has an expired token (`gh auth login -h github.com` required before running `outreach/submit_issues.ps1 -Execute`), and our responsible-disclosure Gmail outreach is staged strictly as a **draft** (`ID=r2687269334715506020`) on `0_0@0thernes.art` so Alexander Stephen Donahue reviews and dispatches every external communication manually.
