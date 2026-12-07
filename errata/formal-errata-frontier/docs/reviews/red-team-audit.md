<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Adversarial Red-Team Audit (`docs/reviews/red-team-audit.md`)

An adversarial red-team review attempted to break every layer of `lts-formal-errata-frontier`. Results are logged under the Build Standard R7 taxonomy:

| Attack Vector | Target Layer | R7 Class | Outcome & Mitigation |
| :--- | :--- | :--- | :--- |
| Planted false theorems (`p1Count 3 = 17`, `IsT0 (indiscreteTopo 2)`, `repairedNonAdj 4 0 3`, `IsOrderInvariant ltsPhi`) | Lean 4.35.0 Kernel | `bug` | **BLOCKED:** All 4 planted false theorems rejected (`rc != 0`) by live Lean kernel in `verify_lean_six_kernels.py` and `tests/test_all.py`. |
| Disguised multi-step modus-ponens reduction (`have tmp := a b; exact tmp` wrapping inline target) | `scripts/lts_lint_patch.py` | `hole` | **BLOCKED:** Caught by both `E7-INLINE-TARGET-CONTAINMENT` and `E7-MODUS-PONENS-SHELL` (verified in `test_mutation_lint_patch_catches_disguised_inline_mp`). |
| Comment-smuggling / guillemet false-positive attack (`/- /- fun h1 h2 => h1 h2 -/ -/` + `«H1_clean»`) | `scripts/lts_lint_patch.py` & Rust lexer | `blindspot` | **BLOCKED:** Nested block comments cleanly stripped; 0 false positives (`test_lts_lint_patch_handles_nested_comments_and_guillemets_zero_false_positives`). |
| Sign perturbation on Hesse qutrit SIC-POVM vector 0 (`-1` -> `+1`) | `QuantumAuditBridge` & Python oracle | `error` | **BLOCKED:** Immediately breaks equiangularity (`normSq != 1`), verified in `test_mutation_hesse_sic_perturbation_detected` and `AdversarialTests.adv_e9_tampered_sic_not_equiangular`. |
| Epistemic overclaim check (is `quantum_rng` real quantum hardware? are open conjectures claimed solved?) | Monograph, README, `CLAIMS.md` | `concern` | **MITIGATED:** Explicit epistemic box on Page 1 of PDF, `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, and pre-registered classical PRNG control (`p_Holm = 0.7615`, null retained). |
| Sibling-agent file contamination during multi-agent workspace run | Repository tree | `conflict` | **MITIGATED:** Isolated entire project cleanly under `lts-formal-errata-frontier/`, purged stale sibling Lean directories, rewrote `AGENTS.md`/`CITATION.cff`/`CONTRIBUTING.md`/`lakefile.toml`, and enforced zero stale tokens in `scripts/harden_3x1000.py`. |
