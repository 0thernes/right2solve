# Frequently Asked Questions (`docs/faq.md`)

### How does the `0thernes` account work on LeftToSolve?
`lefttosolve.com` has no website login or registration form. Your public profile [`https://lefttosolve.com/a/0thernes`](https://lefttosolve.com/a/0thernes) is already live (HTTP 200) and binds automatically to `github.com/0thernes`. Non-PR errata reviews are filed directly via `lefttosolve2/open-math-agents` GitHub Issues using the `review-report.yml` template (`outreach/LTS_ACCOUNT_AND_NON_PR_REVIEW_GUIDE.md`).

### What are the two research pillars in `0thernes/Right2Solve`?
- **Pillar I (Platform, ORMEC Algebra & 23-Page Monograph):** Entity-blind ORMEC scoring verified across 48 zero-`Classical.choice` Lean 4.35.0 theorems (6 independent kernels), Next.js 16 showcase with 7 `/api/*` endpoints, 52 single-class Rule R7 audit findings, and [`dist/Donahue_2026_right2solve_forensic_audit.pdf`](../dist/Donahue_2026_right2solve_forensic_audit.pdf).
- **Pillar II (Spacetime-Causality Quandles, $S_4$ $16^m$ Tower & Dec 7 Errata Frontier):** 60 zero-`Classical.choice` Lean 4.35.0 theorems (6 independent kernels), 9 polyglot/companion engines (Safe Rust, Zig, C11+x86-64 NASM ASM with 6/6 mutants killed, C++20, Eshkol, Python, plus strictly segregated classical companions Moonlab/QGTL/QRNG), tested `tools/lint.py:600` AST DoS patch, and [`dist/Donahue_2026_lts_causality_errata_frontier.pdf`](../dist/Donahue_2026_lts_causality_errata_frontier.pdf).

### Why does $\mathrm{SL}(2,\mathbb{F}_3)$ (order 24, non-metabelian) still fail to separate $L_m$ from $H\#H$, while $S_4$ separates all $L_m$?
The Universal No-Go Theorem in `errata/causality-quandle-s4-tower/lean/LtsCausality/AllenSwenbergClasp.lean` holds whenever $[G'', G] = 1$ ($\mathrm{Inn}(G) = G/Z(G)$ metabelian). $\mathrm{SL}(2,\mathbb{F}_3)$ has central second derived subgroup $\{\pm I\} = Z(G)$, forcing `1,824` colorings for all $L_m$. By contrast, $S_4 \cong V_4 \rtimes S_3$ has $[S_4'', S_4] = V_4 \neq 1$, yielding 4-fold Klein-$V_4$ branching on both wings (`0/576` bad outputs) and $|\mathrm{Hom}(Q(L_m), \mathrm{Conj}(S_4))| = 744 + 288 \cdot 16^m$.

### Do the classical companions (Moonlab WASM, QGTL, QRNG) enter the Lean trust base?
**No.** They run strictly outside the Lean 4.35.0 proof trust base as classical CPU diagnostics (no quantum hardware or hardware entropy claimed).
