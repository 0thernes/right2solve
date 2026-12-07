<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AI Provenance & Runtime Budget Disclosure (`docs/ai.md`)

- **Runtime AI Components:** None (`flags.ai: false` in `repo.yaml`). Zero LLM SDKs, model weights, or API calls are imported or invoked by any script, proof, verifier, or test in this repository.
- **Runtime API Budget:** `budget = $0.00` (100% offline deterministic execution).
- **Authoring AI Assistance:** Generative AI coding and mathematical drafting assistance was used during the authoring of proof scripts, polyglot verifiers, LaTeX prose, and documentation under human direction by Alexander Stephen Donahue.
- **Verification Standard:** No AI-drafted claim is trusted on authority. Every theorem is independently type-checked across six Lean 4 kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) with zero `Classical.choice`, every computational invariant is cross-checked across six languages, every bibliography DOI is live-verified via the Crossref REST API, and every upstream Left to Solve defect is pinned to an immutable Git commit SHA and SHA-256 fixture hash.
