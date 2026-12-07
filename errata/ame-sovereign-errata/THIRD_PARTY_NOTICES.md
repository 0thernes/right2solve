# THIRD_PARTY_NOTICES.md

This repository vendors unmodified MIT-licensed third-party components solely for classical differential quantum-information verification (strictly outside the Lean 4 formal proof trust base):

1. **Moonlab (`third_party/moonlab/`, v1.2.1):**
   - Source: `tsotchke/moonlab` (prebuilt WASM classical state-vector simulator)
   - License: MIT License (original `LICENSE` preserved in `third_party/moonlab/`)
2. **Quantum Geometric Tensor Library — QGTL (`third_party/qgtl/`):**
   - Source: `tsotchke/quantum_geometric_tensor_network` (`differential_geometry.h` / `differential_geometry.c`, unmodified)
   - License: MIT License (original `LICENSE` preserved in `third_party/qgtl/`)
3. **Quantum RNG Classical Mixer Constants (`third_party/quantum_rng/`):**
   - Source: `tsotchke/quantum_rng` (used strictly as a deterministic 64-bit classical mixer, NOT quantum randomness)
   - License: MIT License (original `LICENSE` preserved in `third_party/quantum_rng/`)

Referenced external open-source corpora (NOT vendored into this public repository):
- `google-deepmind/formal-conjectures` (Apache-2.0)
- `lefttosolve2/open-math-agents` (audited read-only at commit `9db35619ffed296f7d6feac02667428f597e31d8`)
