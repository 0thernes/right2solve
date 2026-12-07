# Pre-Registration of Audit Scope & Falsification Criteria (`docs/preregistration.md`)

## Registered Audit Target
- **Snapshot Date:** `2026-12-07`
- **Pinned Repositories:**
  - `github.com/lefttosolve2/open-math-agents` @ `703e2bea58a9db0719815619f7453cbea350677a` (`2026-12-07T08:22:34Z`)
  - `wiki.lefttosolve.com` @ `5886597c3ec493562a608525c26f00d906f75936`
- **Zero-Overlap Constraint:** Strictly disjoint from all 11 prior sibling repositories in the workspace.

## Pre-Registered Hypotheses & Falsification Rules
1. **H1 (`ERR-01`, `arxiv-2609.27384`):** Omitting `regular c K e F` / `regular c K e G` from the RHS of `↔` admits a finite countermodel disproving the formalized equivalence. *Falsified if:* Lean kernel rejects the finite countermodel or upstream `703e2bea` already contains `regular` on both sides.
2. **H2 (`ERR-02`, `mo-172350`):** `Prop`-level `CLDimLT` erases constructive methods while a zero-`Classical.choice` prime-free proof of `dim_CL(F[X]) = 1` exists over Lean 4.35.0 Core. *Falsified if:* `VerifyAxioms.lean` reports `Classical.choice` or `sorryAx` for any Link 2 theorem.
3. **H3 (`ERR-03`, `aist-optimal-komlos-constant`):** Published bounds $1 + \sqrt{2} \le K^* < 6.9013$ are formally provable/auditable without retiring $K^*$, and Kunisky's $2^d \times 2^d$ Haar tree lower bound admits a universal exact $\mathbb{Z}[\sqrt{2}]$ Lean proof for all `d : Nat`. *Falsified if:* depth-4 exhaustive search over `65,536` signings finds a signing with discrepancy `< 1 + (3/4)√2`.
4. **H4 (`ERR-04`, `arxiv-2207.09757`):** `lem-conv2` fails universally for ALL `(N, i)` with `2N + 1 < i` (not just one counterexample) and repairs cleanly with unique peak at `j_max = (i + 1 + N) / 2`. *Falsified if:* any admissible `(N, i, j)` triple violates the repaired unimodality inequality.
5. **H5 (`ERR-05`–`ERR-07`, live `703e2bea` tools):** Live `tools/lint.py` fails on Lean char literal `'"'`, live `tools/review_vote.py` allows 1 objector to veto `k` confirmations, and all 3 unified-diff patches apply cleanly (`git apply --check` exit 0) against frozen `703e2bea` files. *Falsified if:* any patch fails `git apply --check` or live `strip_comments` parses `def c := '"' -- comment` cleanly.

## Stopping Rule
Analysis stops once all 5 links pass all 6 independent Lean 4.35.0 kernels with `0 Classical.choice`, unanimous 4-way FNV-1a64 consensus across polyglot stacks, `0.00 pt` overfull hboxes in the compiled monograph + clean-room arXiv tarball, and 3 documented hardening cycles with `0` unresolved defects.
