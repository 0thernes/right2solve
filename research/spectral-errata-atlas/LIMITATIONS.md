<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Limitations, Scope Boundaries, and Real-vs-Metaphor Accounting (`LIMITATIONS.md`)

## 1. Mathematical & Formalization Boundaries
1. **Link 3 (MO #298064) — General Prime-Power Gauss-Sum Bridge:** Our zero-Mathlib Lean 4 library proves the invertible shear-congruence orbit bijection (`shear_congruence_inv_and_trace_shift`), the universal characteristic-2 identity (`char2_quadratic_form_eq_trace`), odd-dimension $\varepsilon_q$-independence (`odd_dim_pair_factorization`), zero-sum conservation (`delta_sum_zero`), and universal sign violations (`universal_sign_violations`) for arbitrary odd $q$ and dimension $m$, and verifies matrix-level equality $\Delta_q(m,t) = [X^t]G_{q,m}^{\mathrm{alg}}(X)$ directly in the Lean kernel for $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ ($m\le 3$) and via five-way native enumeration over `231,592` matrices up to $(\mathbb{F}_2,5), (\mathbb{F}_3,4), (\mathbb{F}_4,3), (\mathbb{F}_5,3), (\mathbb{F}_7,3)$. Mechanizing the full $m$-dimensional quadratic Gauss-sum character identity over arbitrary prime powers $q = p^r$ in zero-Mathlib Lean 4 remains future work (`ROADMAP.md`).
2. **Link 4 (MO #331165) — Algebraic 1-Jets vs. Analytic Fréchet Derivatives:** To preserve a strictly zero-Mathlib, zero-`Classical.choice` formal core, `Link4_SolenoidalCurrents.lean` formalizes exact 1-jets over $\mathbb{Z}$ with denominator clearing rather than Mathlib's `HasFDerivAt` topology on $\mathbb{R}^3$. Because $\rho_\alpha(x,y,z) = 1+\alpha^2 x^2 \ge 1$ and $v_{\alpha,\beta}(x,y,z) = (0, \beta/(1+\alpha^2 x^2), 0)$ are rational functions with nonvanishing denominator everywhere on $\mathbb{R}^3$, their classical $C^\infty$ partial derivatives coincide identically with the formalized 1-jet formulas at every point.
3. **Link 1 (MO #107437) — Hurwitz Minors Above $C_5$:** The exact algebraic Hurwitz curve and unit-circle miracle factorization `hurwitz_unit_circle_factorization` hold universally for all regular digraphs and all directed cycles $C_n$ ($n \ge 2$). Explicit shifted-characteristic-polynomial Hurwitz minors are machine-checked in Lean for $C_2, C_3, C_4, C_5$ (`H_7 = -19,411,405,625 < 0`) and extended to $C_6, C_7$ in our exact `__int128` C++20 Bareiss oracle (Layer 2).
4. **Link 6 — Abstract Automaton vs. Full Lean 4 Parser:** `Link6_LexerSoundness.lean` formalizes the core six-state lexical mode interaction (normal code, line comment, arbitrarily nested block comments, strings, delimited identifiers, character literals) rather than the entire Lean 4 grammar/Unicode escape specification.

## 2. Epistemic Separation (Real vs. Numerical vs. Metaphor)
- **Layer 1 (Formal Proof):** Only theorems compiled by Lean 4.35.0 and audited by `VerifyAxioms.lean` + the six independent Lean kernels are claimed as machine-checked proofs.
- **Layer 2 (Exact Native Computation):** Rust, Zig, C11+ASM, C++20, Python `Fraction`, and Eshkol perform exact integer/rational arithmetic; they are independent computational cross-checks, not Lean kernel proofs.
- **Layer 3 (`numerical_approximation` & Deterministic Mixer):**
  - Tsotchke **Moonlab WASM** and **QGTL C11** use IEEE-754 `float64` arithmetic; all outputs are strictly tagged `numerical_approximation` and sit completely outside the formal trust base.
  - Tsotchke **QRNG C11** is compiled and executed strictly as a **classical deterministic 64-bit integer PRNG mixer** seeded reproducibly for `120,000` randomized algebraic trials — **no physical quantum hardware or quantum entropy claim is made**.
- **Layer 4 (Forensic Snapshot):** Audit counts apply strictly to `lefttosolve2/open-math-agents` commit `c9fb3b6d83a450096f4325113516a49ad83bf59a` (December 6, 2026) and live endpoints captured that date; upstream repositories may change after our snapshot.

## 3. Publication & Review Status
- **Not peer reviewed:** This manuscript and repository constitute an independent preprint and formal verification technical report.
- **External Grand Challenges:** Claims **0 / 1,900** Mega-Atlas retirements.
- **AI-Assistance Disclosure:** Large language model coding and proof-engineering assistants assisted in drafting Lean proofs, polyglot verifiers, scripts, and prose under the direction and verification standards of Alexander Stephen Donahue; every theorem was independently checked by six Lean kernels and nine computational engines, and every DOI/MathOverflow reference was verified live against Crossref and the StackExchange API.

## 4. Operational Constraint (Local GitHub CLI Token)
- During local packaging on December 6, 2026, `gh auth status` reported an expired OAuth token for `github.com/0thernes`. All git commits, tags, offline bundles (`dist/lts-spectral-errata-atlas-v1.0.0.bundle`), ready-to-file outreach reports (`outreach/`), and Gmail drafts in `0_0@0thernes.art` are prepared cleanly for manual review and push/submission once refreshed.
