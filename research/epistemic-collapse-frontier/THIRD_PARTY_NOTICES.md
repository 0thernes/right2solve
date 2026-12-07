# Third-Party Notices (`THIRD_PARTY_NOTICES.md`)

This repository vendors three minimal, MIT-licensed classical simulation/geometry libraries strictly for differential verification outside the Lean 4.35.0 kernel trust base:

1. **Moonlab (`third_party/moonlab/`, v1.2.1)**
   - Upstream: `https://github.com/tsotchke/moonlab`
   - License: MIT License
   - Usage: Prebuilt classical CPU WebAssembly 4-qubit state-vector simulator invoked by `oracles/quantum_stack/epistemic_moonlab.cjs`.

2. **Quantum Geometric Tensor Library — QGTL (`third_party/qgtl/`)**
   - Upstream: `https://github.com/tsotchke/quantum_geometric_tensor_library`
   - License: MIT License
   - Usage: Unmodified `src/quantum_geometric/distributed/differential_geometry.c` linked with `oracles/quantum_stack/epistemic_qgtl.c` to compute projective Fubini–Study distances in $\mathbb{CP}^{15}$ and $\mathbb{CP}^2$.

3. **Quantum RNG Deterministic Mixers (`third_party/quantum_rng/`)**
   - Upstream: `https://github.com/tsotchke/quantum_rng` (Copyright (c) 2024 Tsotchke)
   - License: MIT License
   - Usage: Deterministic 64-bit classical integer mixer constants and functions mirrored bit-identically in `oracles/quantum_stack/epistemic_qrng.c` and `epistemic_moonlab.cjs` (explicitly disclosed as classical deterministic PRNG arithmetic, not hardware quantum entropy).

4. **Upstream Frozen Forensic Fixtures (`data/lts_2026_12_07_snapshot/`)**
   - Source: `https://github.com/lefttosolve2/open-math-agents` commit `703e2bea58a9db0719815619f7453cbea350677a` (Apache-2.0 / MIT upstream extracts reproduced strictly as minimal commit-pinned evidence fixtures for scholarly audit and errata verification).
