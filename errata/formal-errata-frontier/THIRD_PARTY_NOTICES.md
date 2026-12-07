<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Third-Party Notices & Provenance (`THIRD_PARTY_NOTICES.md`)

This repository is dual-licensed (`Apache-2.0` for original code; `CC-BY-4.0` for original manuscripts, datasets, outreach drafts, and documentation). It incorporates verbatim forensic fixtures and vendored third-party verification libraries under compatible open-source licenses:

| Component | Path | Upstream Origin | License | Purpose |
| :--- | :--- | :--- | :--- | :--- |
| Left to Solve (`open-math-agents`) Verbatim Fixtures | `data/lts_evidence/fixtures/*.lean` | `https://github.com/lefttosolve2/open-math-agents` (commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`) | Apache-2.0 | SHA-256-locked forensic audit fixtures for errata `E1`–`E8` |
| Moonlab WASM Quantum Statevector Runtime | `third_party/moonlab/` | Tsotchke Moonlab (`PROVENANCE.md`, `LICENSE` inside directory) | MIT | Offline numerical statevector replay for qubit SIC-POVM & Scott purity cross-check |
| Quantum Geometric Tensor Library (QGTL) | `third_party/qgtl/` | Tsotchke QGTL (`PROVENANCE.md`, `LICENSE` inside directory) | MIT | Offline Fubini–Study differential geometry metric evaluation |
| Quantum RNG Reference Implementation | `third_party/quantum_rng/` | Tsotchke Quantum RNG (`PROVENANCE.md`, `LICENSE` inside directory) | MIT | Paired QRNG vs deterministic PRNG statistical control experiment |

Full upstream license texts and commit provenance files are preserved verbatim inside each `third_party/<component>/` directory and `data/lts_evidence/errata_corpus.json`.
