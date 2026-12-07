<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Frequently Asked Questions (`docs/faq.md`)

**Q: Does this repository claim to solve any Clay Millennium Problem or open conjecture?**  
**No.** It explicitly resolves `0 / 1,900` grand open conjectures in Left to Solve. Each formal repair in `lean/LTSFormalErrata/` resolves a concrete, explicitly scoped mathematical regime (e.g., treewidth `0` for `E1`, $\mathbb{P}^1 \subset \mathbb{P}^2$ for `E4`, finite $T_1$ spaces for `E5`, 2D punctured faces for `E6`, and $d \in \{2, 3\}$ SIC-POVMs for `E9`).

**Q: Why use zero Mathlib and zero `Classical.choice`?**  
Zero-Mathlib Lean 4.35.0 proofs compile from scratch in under 2 seconds, export a compact 17.02 MB transitive proof cone suitable for independent Rust (`nanoda_bin`) and formally verified (`con-leche`, `con-ron`) kernels, and avoid accidental dependence on unexamined classical axioms or heavyweight library instances.

**Q: Is `third_party/quantum_rng` real quantum hardware randomness?**  
**No.** It is an ordinary deterministic 64-bit classical integer mixer (`hadamard_mix` / `splitmix64`). Our pre-registered 64-batch statistical control (`docs/preregistration.md`) explicitly verifies null equivalence against `xorshift64*`.

**Q: Have the GitHub issues in `outreach/` already been posted automatically?**  
**No.** `outreach/dispatch_gh_issues.ps1` runs in dry-run mode by default so the author can review every draft and verify upstream commit status before submitting.
