# LTS Review Report — `aist-optimal-komlos-constant` (PR #164374)

- **Problem ID:** `aist-optimal-komlos-constant`
- **Pinned Upstream Commit:** `703e2bea58a9db0719815619f7453cbea350677a` (`2026-12-07T08:22:34Z`)
- **Current Status:** `pending` proof (`98` pts — #3 highest pending bounty on LTS; PR #164374 by `@LocalSymmetry`, 4,909 lines)
- **Recommended Reclassification:** `known` / `misstated` (Goalpost Substitution of Open Value-Determination Problem)
- **Disproof Taxonomy Class:** Goalpost Substitution / Discrepancy Bound (`ERR-03`)

## Summary of Defect
The source open problem asks to **determine the optimal Komlós constant $K^*$**. As `statements/aist-optimal-komlos-constant.lean` itself candidly notes, determining an unknown real constant cannot be posed directly as a yes/no theorem; instead, the statement substitutes the conjunction of two already-published bounds:
- Lower bound $K^* \ge 1 + \sqrt{2}$ (Kunisky 2021, *On the Komlós Conjecture*, `arXiv:2102.04393`), and
- Upper bound $K^* < 6.9013$ (Akbas–Sra, September 2026).

While PR #164374 is an impressive formalization of those two known bounds, awarding **98 open-problem points** (higher than genuine unsolved conjectures) for formalizing published bounds while the open gap $K^* \in [2.4142, 6.9013)$ remains completely open misrepresents the status of the problem on the public leaderboard.

## Complementary Machine-Checked Contribution
In `lean/LtsEpistemic/Link3_KomlosDiscrepancy.lean` (zero Mathlib, zero floats, zero `Classical.choice`, verified across 6 independent Lean 4.35.0 kernels), we give an exact algebraic proof in $\mathbb{Z}[\sqrt{2}]$ of:
- `komlos_dim1_exact_upper` & `komlos_dim1_tight` ($K(1) = 1$),
- `haarCol_normSq_exact` & `haarCol_orthogonal` (exact $2^d \times 2^d$ orthonormal Haar basis for all $d \in \mathbb{N}$), and
- `kunisky_haar_discrepancy_all_depths`: universal exact identity $\sigma \cdot (\tilde{H}_d \varepsilon)_{p^*} = (1 + \sqrt{2})(\sqrt{2})^d - \sqrt{2}$ for every depth $d \in \mathbb{N}$ and every signing, cross-checked exhaustively across all `65,536` depth-4 signings in Rust/Zig/C11/C++20 and in $\mathbb{CP}^{15}$ via Moonlab WASM and QGTL.

## Recommendation
Reclassify `aist-optimal-komlos-constant` from `open` (`98` pts) to `known` (formalization of published 2021/2026 bounds) so leaderboard points accurately reflect open-problem resolution.

---
*Submitted constructively by Alexander Stephen Donahue (`Right2Solve`, ORCID `0009-0006-8168-9648`).*
