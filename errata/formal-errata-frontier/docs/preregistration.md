<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Pre-Registered Statistical Control Protocol (`docs/preregistration.md`)

- **Study Title:** Paired Classical Statistical Control of the Tsotchke `quantum_rng` 64-Bit Mixer vs `xorshift64*` PRNG on Manin Coprime Sampling and Order-Invariant FO Stress-Testing
- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
- **Pre-Registration Date:** 2026-12-06 (frozen before executing `scripts/run_quantum_stack.py`)
- **Epistemic Tag:** `classical_prng_control_not_quantum_hardware`

## 1. Hypotheses
Because Tsotchke's `third_party/quantum_rng` implements a deterministic classical 64-bit integer mixer (`hadamard_mix` / `splitmix64`) rather than a physical quantum entropy source, we explicitly pre-register the **null equivalence hypothesis** ($H_0$):
- **$H_{0,1}$ (Manin / Schanuel Coprime Rate Equivalence):** Across $B = 64$ paired independent seed batches ($N = 10{,}000$ uniformly sampled pairs $(a, b) \in \{1, \dots, 100{,}000\}^2$ per batch, $640{,}000$ pairs per generator), the mean batch coprime fraction of `quantum_rng` and `xorshift64*` shows zero statistically significant difference from each other or from the theoretical Schanuel density $6 / \pi^2 \approx 0.6079271019$.
- **$H_{0,2}$ (Order-Invariant FO Soundness Under Randomized Orders):** Across all $640{,}000$ randomized 1-colored $n=8$ graphs and Fisher–Yates permutations per generator, both generators produce **exactly `0` violations** of Link 1 (`order_invariant_fo_collapse_tw0`).

## 2. Primary Endpoints & Analysis Plan (Fixed Before Execution)
1. **Base Seed:** `BASE_SEED = 20261206` (batch $b \in \{0,\dots,63\}$ seeded deterministically by `BASE_SEED + b * 0x9E3779B9`).
2. **Primary Test Statistics:**
   - Two-sided exact paired sign-flip permutation test ($10{,}000$ deterministic permutations) comparing `qrng_rate[b] - prng_rate[b]` ($H_{0,1a}$).
   - Two-sided one-sample permutation test comparing `qrng_rate[b] - 6/pi^2` ($H_{0,1b}$) and `prng_rate[b] - 6/pi^2` ($H_{0,1c}$).
3. **Multiple-Testing Control:** Holm–Bonferroni step-down adjustment across the 3 primary hypotheses at family-wise $\alpha = 0.05$.
4. **Effect Size & Confidence Intervals:** Cliff's delta ($\delta \in [-1, 1]$) and 10,000-resample percentile bootstrap 95% CI for mean paired difference.
5. **No Cherry-Picking Rule:** Seeds, batch count ($64$), trial count ($10{,}000$), and all test statistics are fixed prior to running `stack/errata_qrng.c`; raw per-batch counts are saved verbatim in `results/qrng_statistical_report.json`.
