# Research Preregistration & Kill Criteria (`PREREGISTRATION.md`)

**Principal Investigator:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, GitHub/LTS handle: `0thernes`)  
**See also:** [`docs/plan/kill-criteria.md`](docs/plan/kill-criteria.md) and [`CLAIMS.md`](CLAIMS.md)

## Pillar I Hypotheses (Registered 2026-12-04)
- **H-I.1 (Entity-Blind ORMEC Dominance):** Under the standard `(30, 30, 25, 15)` weighting and across all `154,751` admissible integer weight simplex vectors with `wC <= 50`, the `0thernes` multi-kernel corpus strictly dominates all 14 benchmarked LTS solver entities (`min_margin >= 500`), while honestly losing at pure throughput (`wC = 100`, plus sharp refutation at `wC = 51`).
- **H-I.2 (Ledger Conservation):** Every public row and point total in the pinned LTS ledger (`35,558` PRs, `954,140` pts) satisfies exact arithmetic conservation and strictly single-class Rule R7 classification (`52` findings: `32` Math/Formal + `20` Passive Web/SRE).

## Pillar II Hypotheses (Registered 2026-12-07 — Zero Target Overlap)
- **H-II.1 (Universal Central-by-Metabelian No-Go):** Every group satisfying $[G'', G] = 1$ (including all dihedral groups $D_n$ and non-metabelian $\mathrm{SL}(2,\mathbb{F}_3)$) yields an image-subquandle-preserving bijection $\mathrm{Hom}(Q(H\#H), \mathrm{Conj}(G)) \simeq \mathrm{Hom}(Q(L_m), \mathrm{Conj}(G))$ for all $m \ge 0$.
- **H-II.2 (Minimal Separation at $S_4$):** $S_4 \cong V_4 \rtimes S_3$ (order 24) is the unique minimal separating group with exact closed-form tower $744 + 288 \cdot 16^m$.
- **H-II.3 (Live LTS Formalization Defects):** PR `#213545` (Skewes) collapses to $N=2$ via offset $\mathrm{Li}(2)=0$ whereas $\pi(n) < \mathrm{li}(n)$ for $2 \le n \le 200$; `mo-263955` forces $X = \emptyset$; `tools/lint.py:600` admits `**` exponentiation DoS mitigated by a bounded AST parser.

## Ethical & Operational Kill Criteria
- Zero live exploitation of `tools/lint.py:600` against LeftToSolve infrastructure (strictly offline tests only).
- Zero automated spamming of third-party GitHub repositories or email inboxes; every review issue and author erratum is verified, polite, and staged for explicit human confirmation.
- Every numerical discrepancy found during execution (such as refining the Skewes offset failure set to `{2, 3, 4, 5, 7}` after verifying $\mathrm{Li}(8) > 4 = \pi(8)$) is documented transparently.
