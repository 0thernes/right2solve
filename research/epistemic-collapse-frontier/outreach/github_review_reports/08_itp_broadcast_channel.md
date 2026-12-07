# Title: Review: itp-broadcast-channel — Disproof formalizes already-published arXiv:2608.19869 (Huang, Liu & Liu, Aug 2026)

### Problem or step id

itp-broadcast-channel

### Finding

The problem was already settled elsewhere (paper, OEIS, MathOverflow, earlier proof)

### Pull request concerned (if any)

#219171

### Evidence

The exact conjecture formalized in `statements/itp-broadcast-channel.lean` (`∀ kX kY₁ kY₂ W, IsBC W → bcCapacityRegion W = martonInnerBound W`, asserting optimality of Marton's inner bound for all discrete memoryless two-receiver broadcast channels) was disproved in the literature nearly four months prior to PR #219171 (`2026-12-07T11:38Z`):

- **Primary source:** Mian Huang, Yanxiao Liu, and Yi Liu, *"Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel"*, https://arxiv.org/abs/2608.19869 (submitted `2026-08-20`).
- **Quoted directly in `statements/itp-broadcast-channel.lean` (lines 14–16):**
  > `Note: the source records an unrefereed 2026 claim (Huang–Liu–Liu, arXiv:2608.19869) that this equality fails for some channel, so the statement may well be false; it is stated as the source states it.`
- **Quoted directly in `proofs/itp-broadcast-channel.lean` (lines 1–3):**
  > `/- Disproof of itp-broadcast-channel (non-tightness of Marton's inner bound).`
  > `   Formalizes Huang-Liu-Liu (arXiv:2608.19869) + Anantharam-Gohari-Nair (2019)`
  > `   cardinality reduction + kernel-verified rational witness & simplex B&B certificate. -/`

PR #219171 is a substantial and valuable Lean formalization of an existing August 2026 arXiv disproof, so under the Left to Solve outcome definitions (`known = a result already proved in the literature, now formalized in Lean`) it should be classified as `known` rather than an open-problem (`open`) resolution.

Frozen snapshot & audit archive: https://github.com/0thernes/Right2Solve (Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`).

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
