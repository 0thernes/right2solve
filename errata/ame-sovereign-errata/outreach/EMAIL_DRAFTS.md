# Draft Outreach Emails (FOR AUTHOR REVIEW ONLY — NOT SENT)

> **Status:** Draft-only for review by Alexander Stephen Donahue (`0_0@0thernes.art`).
> **Do not auto-send.** Verify recipient addresses and any upstream changes on
> `lefttosolve2/open-math-agents` before sending.
>
> **Important Responsible-Disclosure Note:** Any verifier/linter security issues
> (`tools/lint.py`, `tools/prooflen.py`, `OMA.answer` helper-def guards) MUST be
> submitted **privately** via GitHub Security Advisories per `SECURITY.md`
> (`https://github.com/lefttosolve2/open-math-agents/security/advisories/new`) using
> the companion private security advisory draft maintained strictly outside this
> public Git repository.

---

## Email Draft 1 — Left to Solve / Open Math Agents Maintainers (Constructive Audit, Repairs, and 4 OpenQuantumProblem35 Proofs)

- **To:** Left to Solve Maintainers (via repository contact / GitHub maintainer email listed on profile or `lefttosolve.com`)
- **Subject:** Constructive Lean 4 Errata, Non-Degenerate Repairs (5 Confirmed Problems), and 4 Unsolved OpenQuantumProblem35 Reduction Proofs (`commit 9db35619`)

Dear Left to Solve Maintainers,

First, thank you for building and openly publishing `lefttosolve2/open-math-agents`, `lefttosolve.com`, and `wiki.lefttosolve.com`—making the full proof corpus, review records, and reduction trees inspectable makes rigorous community auditing possible.

During a systematic offline audit pinned to commit `9db35619ffed296f7d6feac02667428f597e31d8` (2026-12-06), I identified several concrete errata where formal statements, post-review shortest-proof overwrites, or web/wiki surfaces diverged from the intended mathematics—and prepared **machine-checked Lean 4 repairs and new proofs** for every single one:

1. **Post-review proof-golfing overwrites on `confirmed` entries (`mo-107437`, `oeis-a357127`, `mo-217457`, plus `mo-463783`):**
   - On `mo-107437` (PR #35021), `oeis-a357127` (PR #24312), and `mo-217457` (PR #28432), a genuine reviewed counterexample described in `content/open_review.json` was later replaced by a shorter degenerate witness (`1 x 1` zero matrix, `a(2)=a(3)=1`, or `(X, 0, 0)`), while `open_review.json` stayed `"confirmed"` describing the old proof.
   - I have prepared drop-in Lean 4.33.1 Mathlib repairs (`lean-bridge/`) restoring strictly non-degenerate witnesses—plus strictly stronger results: a full zero-`Classical.choice` Routh–Hurwitz phase-transition theorem for all directed cycles `C_n`, an infinite constructive counterexample family over every prime `p = 3 (mod 4)` for `mo-298064`, a universal proof of Bouras Conjecture 1 and exact GCD obstruction formula for `oeis-a357127`, a smooth non-constant density witness `rho = e^x, v = (0, e^-x, 0)` for `mo-331165`, and the exact period-3 symmetric PMF `P(0,0,0)=1/4, P(1,1,1)=3/4` for `mo-217457`.
2. **All 4 currently unsolved `OpenQuantumProblem35` `R1.H2` reduction steps (`ame_10_6_open`, `ame_11_3_open`, `ame_8_6_open`, `ame_11_6_open`):**
   - All four structural `H2` steps compile cleanly against `FormalConjectures` (Lean 4.33.1) with zero `sorryAx` and standard axioms `[propext, Classical.choice, Quot.sound]`, and are ready to submit as PRs crediting the reduction authors (`@tongenspace`, `@webtrading111`).
3. **Web & Wiki Hygiene (`lefttosolve.com` & `wiki.lefttosolve.com`):**
   - `/api/solved` currently truncates at 9,474,048 bytes (invalid JSON), `/papers` includes a 404 link (`opg-alexas-conjecture-on-primality`), and `wiki.lefttosolve.com` displays `flagged` problems without propagating their `flagged` badge from `open_review.json`.
4. **Private Security Note:**
   - Per `SECURITY.md`, I have separately prepared a private GitHub Security Advisory regarding lexical edge cases in `tools/lint.py` / `tools/prooflen.py` and `OMA.answer` helper definitions, with minimal unified patches and zero public disclosure of bypass payloads.

Everything is compiled, six-kernel verified (for our zero-Mathlib core), and packaged with reproducible scripts and a companion working preprint. I would be glad to open individual PRs/issues in whatever cadence is easiest for your team to review.

Warm regards,

Alexander Stephen Donahue
Independent Researcher, Spokane, WA, USA
ORCID: https://orcid.org/0009-0006-8168-9648
Email: 0_0@0thernes.art | Web: https://0thernes.art | GitHub: https://github.com/0thernes

---

## Email Draft 2 — OEIS A357127 Author / OEIS Editors (Alain Bouras & OEIS Sequence Maintainers)

- **To:** OEIS Editors / Alain Bouras (via OEIS sequence contribution portal `https://oeis.org/A357127`)
- **Subject:** Machine-Checked Lean 4 Proof of Conjecture 1 and Exact GCD Obstruction Formula (Refuting Conjecture 2) for OEIS A357127

Dear OEIS Editors and Alain Bouras,

I am writing to share a fully machine-checked Lean 4 resolution of the two conjectures listed on OEIS A357127 (along with a clarification regarding an automated refutation recorded on Left to Solve):

1. **Conjecture 1 (Proved Universally):** For every integer $n \ge 2$ with $a(n) \ne 1$, letting $p = a(n) = \mathrm{gpf}(n^3 - 1) > n$, the twin index $m = p - n - 1$ always satisfies $2 \le m < p$, $m \ne n$, and $a(m) = p$. (Verified in Lean 4.35.0 without Mathlib or `Classical.choice`, and independently in Lean 4.33.1 with Mathlib.)
2. **Exact Sum Identity & GCD Obstruction Formula (Refuting Conjecture 2 Non-Degenerately):** For any twin pair $2 \le n < m$ with $a(n) = a(m) = p > 1$, necessarily $n + m + 1 = p$ and
   $$\gcd(n^2 + n + 1, m^2 + m + 1) = p \cdot \gcd\!\left(\frac{n^2 + n + 1}{p},\, m - n\right).$$
   Thus Conjecture 2 holds if and only if $\gcd((n^2+n+1)/p, m - n) = 1$. The smallest non-degenerate counterexample is $(n, m) = (35, 61)$ with $a(35) = a(61) = 97$ and $\gcd(1261, 3783) = 1261 = 97 \times 13 \ne 97$. Exhaustive cross-checked computation over $n \le 5000$ finds exactly 206 non-degenerate counterexample pairs and zero exceptions to Conjecture 1 or the GCD formula.

I would be happy to submit the concise theorem note and formalization reference as a comment/update on A357127 if helpful.

Best regards,

Alexander Stephen Donahue
Independent Researcher, Spokane, WA, USA
ORCID: https://orcid.org/0009-0006-8168-9648
Email: 0_0@0thernes.art

---

## Email Draft 3 — Open Quantum Problems (Problem 35 / Table of AME States Maintainers)

- **To:** Felix Huber / Nikolaj Wyderka (Open Quantum Problems Problem 35 / AME Table maintainers, via publicly listed academic emails)
- **Subject:** Machine-Checked Lean 4 Formalizations of Structural AME Sufficiency Criteria (`OpenQuantumProblem35`) and Zero-Mathlib `AME(6, 2)` Verification

Dear Prof. Huber and Dr. Wyderka,

Thank you for maintaining the Open Quantum Problems Problem 35 entry and the Table of AME States.

As part of a formal-verification audit and contribution to Lean 4 formalizations of `FormalConjectures.OpenQuantumProblems.35`, I have machine-checked four structural AME sufficiency theorems in Lean 4.33.1 (`FormalConjectures` + Mathlib, zero `sorry`, standard axioms only):
1. Even-cut complement symmetry and automatic normalization for $n = 2k$ (`ame_10_6_open.R1.H2`);
2. General Frobenius-distance Scott purity lower bound and equality characterization (`ame_11_3_open.R1.H2`);
3. Discrete Heisenberg–Weyl Fourier inversion for arbitrary local dimension $d \ge 2$ (`ame_8_6_open.R1.H2` and `ame_11_6_open.R1.H2`).

To be completely transparent about scope, these proofs discharge the four structural reduction lemmas in the Left to Solve reduction trees—they do **not** claim to resolve the open existence questions for $\mathrm{AME}(10,6)$, $\mathrm{AME}(11,3)$, $\mathrm{AME}(8,6)$, or $\mathrm{AME}(11,6)$. In addition, we verified the 6-qubit 5-wheel graph state $|W_5\rangle$ as an exact $\mathrm{AME}(6, 2)$ / $\llbracket 6, 0, 4 \rrbracket_2$ state in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 across six independent Lean kernels.

I am sharing this purely as a courtesy update in case formalization links are of interest for the Problem 35 bibliography.

Best regards,

Alexander Stephen Donahue
Independent Researcher, Spokane, WA, USA
ORCID: https://orcid.org/0009-0006-8168-9648
Email: 0_0@0thernes.art
