# STATEMENT_FIDELITY.md — Formal Statement Fidelity Audit

Every formal theorem in `lean/` and `lean-bridge/` is mapped line-for-line against the upstream textbook, OEIS, MathOverflow, or `FormalConjectures` specification to rule out degenerate loopholes or vacuous encodings:

1. **`MO-107437` (`lean/LTSAudit/CycleBlockSpectrum.lean` & `lean-bridge/MO107437_NonDegenerateRepair.lean`):**
   - Exact upstream signature `TargetMain` matches `OMA.S_mo_107437.main` verbatim (`blockM A = fromBlocks (B - A) (-A) (A - B) D`).
   - Witness `c4Adj` explicitly satisfies `n = 4 >= 2`, `IsZeroOneAdj`, `IsLoopFree`, and `StronglyConnected` (ruling out LTS's `1 x 1` zero-matrix degeneracy).
2. **`MO-298064` (`lean/LTSAudit/SymMatrixTraceRank.lean` & `lean-bridge/MO298064_NonDegenerateRepair.lean`):**
   - Exact upstream `traceRankFamily` definition (`M.IsSymm ∧ M.rank = t ∧ M.trace = a`).
   - Witness uses `m = 2 >= 2` over `ZMod 3` (Mathlib bridge) and every prime `p ≡ 3 (mod 4)` (zero-Mathlib core), ruling out LTS's `1 x 1` degeneracy.
3. **`OEIS A357127` (`lean/LTSAudit/A357127Complete.lean` & `lean-bridge/OEIS_A357127_CompleteRepair.lean`):**
   - Exact upstream definitions `A081257` and `a n` match `OMA.S_oeis_a357127` verbatim.
   - Witness `(35, 61)` explicitly satisfies `a 35 = a 61 = 97 > 1` (ruling out LTS's `a 2 = a 3 = 1` degeneracy), AND `conjecture1_universal` proves Bouras Conjecture 1 universally for all `n >= 2`.
4. **`MO-331165` (`lean/LTSAudit/SolenoidalCurrentPDE.lean` & `lean-bridge/MO331165_NonDegenerateRepair.lean`):**
   - Exact upstream definitions `Space`, `coordDeriv`, `grad`, `divField`, `current`.
   - Witness `rho(x) = exp(x 0)`, `v(x) = (0, exp(-x 0), 0)` satisfies `0 < rho x`, `Differentiable ℝ`, `grad rho x != 0`, and `v x ⊥ grad rho x` everywhere (ruling out LTS's constant-density degeneracy).
5. **`MO-217457` (`lean/LTSAudit/InsuranceRecurrenceDet.lean` & `lean-bridge/MO217457_NonDegenerateRepair.lean`):**
   - Exact upstream definitions `Claims`, `mass`, `total`, `seq`, `alpha`, `beta`, `detAt`.
   - Witness `P(0,0,0) = 1/4, P(1,1,1) = 3/4` satisfies `a 0 = b 0 = c 0 = s 0 = 1/4 ∈ (0, 1)` (ruling out LTS's `(X, 0, 0)` degeneracy).
6. **`OpenQuantumProblem35` (`lean-bridge/OpenQuantumProblem35_*.lean` & `lean/LTSAudit/ScottPurityAndAME6.lean`):**
   - Exact upstream definitions imported directly from `FormalConjectures.OpenQuantumProblems.«35»` (`StateVector`, `Config`, `IsNormalized`, `IsAME`, `reducedDensityFirst`, `maximallyMixed`, `permuteState`).
   - Zero modification to upstream `FormalConjectures` definitions; zero `sorryAx`; zero `native_decide`.
7. **Non-Vacuity & Adversarial Negative Controls (`lean/LTSAudit/NonVacuity.lean`, `lean/LTSAudit/AdversarialTests.lean`, Palomar Live Tamper Gate):**
   - Every major hypothesis is inhabited by a concrete witness, and mutating a theorem causes `lean` to exit with code 1 (`results/six_kernels_report.json`).
