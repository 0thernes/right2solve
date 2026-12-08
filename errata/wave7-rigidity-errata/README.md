# Wave-7 Zero-Overlap Lean 4.35.0 Rigidity & Formal Errata Suite (`lts-wave7-rigidity-errata`)

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), GitHub `@0thernes`, `0_0@0thernes.art`)
- **Licenses:** Code, Lean proofs, and oracles under [Apache-2.0](LICENSE); documentation, errata reports, and outreach drafts under [CC-BY-4.0](LICENSE-DOCS).
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, **zero `Classical.choice`**, zero `sorry`, zero `native_decide`).

## Headline Verification Receipts (Executed Locally)

- **Six-Kernel Independent Lean 4.35.0 Verification (`scripts/verify_six_kernels.py` → `results/six_kernels_report.json`):**
  1. `lean 4.35.0 --wfail`: **PASS** (`0.203s`, 0 warnings)
  2. `leanchecker --fresh LtsWave7.All`: **PASS** (`44.142s`)
  3. `leanchecker-paranoid --fresh LtsWave7.All`: **PASS** (`51.475s`)
  4. `con-leche --verified` (`leanexport` 25 targets, 5,566,134 B): **PASS** (`0.511s`)
  5. `con-ron --verified`: **PASS** (`0.414s`)
  6. `nanoda_bin` (`unpermitted_axiom_hard_error: true`, strictly `["propext", "Quot.sound"]`): **PASS** (`0.452s`)
  - **Negative Tamper Gate (`(2051 : Nat) = 0 := by decide`):** Rejected (`rc=1`) **PASS**
  - **Headline Theorems:** **25/25** verified (**12** zero-axiom, **0** `Classical.choice`).
- **Independent Polyglot Differential Oracles:**
  - Safe Rust (`oracles/rust-wave7/`, `#![forbid(unsafe_code)]`, `#![deny(warnings)]`, `4/4` unit tests, `cargo clippy --all-targets -- -D warnings` clean): scanned **1,929,500** rational simplex distributions (`D = 1..80`), confirming **320** Dirac solutions, **20** uniform interior solutions, **0** spurious solutions; verified $2^k$ hypercube rigidity (`k = 2..12`); verified Roberts's Bool cover (`0` singleton refinements) and all `729` endomap pairs on `Fin 3` (`540` surjective 2-covers, `252` non-singleton-refinable); verified exact `primePi` scaled integer variances (`N=20 → 2051`, `N=50 → 43116`, `N=100 → 490400`, `N=1000 → 2158972871`, `N=10000 → 11802507411184`).
  - Python Exact Arithmetic (`oracles/python_wave7_oracle.py`): bit-for-bit agreement with Safe Rust.
- **Pytest + Hypothesis (`pytest tests/test_wave7.py -v`):** **6/6 PASS** (`1,100` Hypothesis property cases, zero-LLC hygiene check).

## Seven Zero-Overlap Audited Pending LeftToSolve Targets (387 Documented Points Exposure)

| Target ID | Pending Author | Pts | Finding Class | Formalized Resolution / Discovery |
|---|---|---:|---|---|
| `mo-54048` | `marcusbuffett` | 62 | `hole` (Dirac degeneracy loophole) | Proved exact 5-point variety on `Fin 4` (4 Dirac corners + unique isolated uniform center) AND infinite $2^k$ hypercube pair-parity rigidity for all $k \ge 2$. |
| `mo-432845` | `DanielZagaynov` | 45 | `conflict` (prior art + `PEmpty` cover loophole) | Exposed `PEmpty` empty-cover vacuity + constructively formalized finite jointly-surjective Grothendieck topology & David Roberts's non-empty 2-point `Bool` cover with 0 singleton refinements. |
| `mo-355437` | `AhmAbd` | 47 | `bug` (total statement substitution — zero primes) | Exposed prime-decoupled substitution + proved constructive trial-division `primePi` has strictly positive scaled integer variance (`2051` on `N=20`, `43116` on `N=50`). |
| `arxiv-2506.23498` | `kaceymon` | 60 | `issue` (already proved `lem:warmup2`) | Documented in `outreach/REVIEW_arxiv_body_lemmas_wave7.md`. |
| `arxiv-2503.06459` | `yhay81` | 60 | `issue` (already proved `Lemma C.4`) | Documented in `outreach/REVIEW_arxiv_body_lemmas_wave7.md`. |
| `arxiv-2003.01415` | `kaceymon` | 57 | `bug` (already proved `Appendix A.2 Prop 1` + `integral_undef`/`Real.log_zero`) | Documented in `outreach/REVIEW_arxiv_body_lemmas_wave7.md`. |
| `arxiv-1909.05456` | `kaceymon` | 56 | `issue` (already proved `Lemma 1.16`) | Documented in `outreach/REVIEW_arxiv_body_lemmas_wave7.md`. |

## Verbatim `#print axioms` Output (`results/lean_axioms.txt`)

```text
'LtsWave7.BernsteinRigidity.dirac_satisfies_every_independence_pair' depends on axioms: [propext]
'LtsWave7.BernsteinRigidity.unif4_bernstein_and_full_support' depends on axioms: [propext]
'LtsWave7.BernsteinRigidity.bernstein_fin4_full_support_unique_uniform' depends on axioms: [propext, Quot.sound]
'LtsWave7.BernsteinRigidity.bernstein_fin4_exact_five_points' depends on axioms: [propext, Quot.sound]
'LtsWave7.BernsteinRigidity.pair_parity_indep_forces_half' depends on axioms: [propext, Quot.sound]
'LtsWave7.BernsteinRigidity.hypercube_pair_parity_forces_uniform_all_k' depends on axioms: [propext, Quot.sound]
'LtsWave7.GrothendieckCoverErratum.mo432845_empty_cover_vacuity' does not depend on any axioms
'LtsWave7.GrothendieckCoverErratum.surjective_contains_id' does not depend on any axioms
'LtsWave7.GrothendieckCoverErratum.surjective_stable_under_pullback' does not depend on any axioms
'LtsWave7.GrothendieckCoverErratum.surjective_stable_under_comp' does not depend on any axioms
'LtsWave7.GrothendieckCoverErratum.robertsBoolCover_surjective' does not depend on any axioms
'LtsWave7.GrothendieckCoverErratum.roberts_bool_cover_no_singleton_refinement' does not depend on any axioms
'LtsWave7.PrimeSubstitutionErratum.sumSqDev_nonneg' depends on axioms: [propext, Quot.sound]
'LtsWave7.PrimeSubstitutionErratum.mo355437_decoupled_from_primes' depends on axioms: [propext, Quot.sound]
'LtsWave7.PrimeSubstitutionErratum.primePi_checkpoints' does not depend on any axioms
'LtsWave7.PrimeSubstitutionErratum.prime_pi_window_variance_strictly_positive' does not depend on any axioms
'LtsWave7.PrimeSubstitutionErratum.wave7_audited_points_exact' does not depend on any axioms
'LtsWave7.NonVacuity.nonvac_unif4_bernstein' depends on axioms: [propext]
'LtsWave7.NonVacuity.nonvac_hypercube_k3' does not depend on any axioms
'LtsWave7.NonVacuity.nonvac_roberts_cover' does not depend on any axioms
'LtsWave7.NonVacuity.nonvac_mo355437_zero_dummy' depends on axioms: [propext, Quot.sound]
'LtsWave7.AdversarialTests.skewed4_fails_bernstein' depends on axioms: [propext, Quot.sound]
'LtsWave7.AdversarialTests.dirac0_bernstein_but_not_full_support' depends on axioms: [propext]
'LtsWave7.AdversarialTests.nonhalf_marginal_fails_pair_parity' depends on axioms: [propext, Quot.sound]
'LtsWave7.AdversarialTests.const_seq_zero_variance' does not depend on any axioms
```
