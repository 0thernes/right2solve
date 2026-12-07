<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Third-party files

This folder holds unmodified copies of files from three MIT-licensed projects by Tsotchke. They are used only by the classical quantum-information Yang–Baxter braiding demonstration of Section 6 of the paper (`stack/`), which simulates our Lean-verified order-4 non-medial involutory quandle `nonMedialQ4` as a 6-qubit unitary Quantum Yang–Baxter braid operator $R|x,y\rangle = |x \triangleright y, x\rangle$ and evaluates the Fubini–Study quantum metric along its unitary braid interpolation. **No theorem, formal Lean proof, certificate, or atlas count in this repository depends on them.**

| Folder | What is copied | Used by | Pinned upstream commit | License |
|---|---|---|---|---|
| `moonlab/` | `moonlab.wasm`, `moonlab.js` (prebuilt WebAssembly build of the Moonlab state-vector simulator, upstream version 1.2.1) | `stack/sd_moonlab.cjs` | `cd3b2347e3739327548708073d7e4ac710cc6a6c` | MIT (`moonlab/LICENSE`) |
| `qgtl/` | `differential_geometry.c` and its header from `quantum_geometric_tensor`; `stub/cblas.h` is an empty stand-in written for this project | `stack/sd_qgtl.c` | `770994aa8ddd858e6bb16eebb25250a7b9f67c96` | MIT (`qgtl/LICENSE`) |
| `quantum_rng/` | `quantum_rng.c`, `quantum_rng.h`, `secure_memory.h` | reference for the mixer block in `stack/sd_qrng.c` | `1a77e77f803c63883349b658361c06401cd8ceb7` | MIT (`quantum_rng/LICENSE`) |

Each folder has a `PROVENANCE.md` with the upstream path and Git blob hash of every copied file.

## Honest labels

* Moonlab is a **classical** CPU state-vector simulator. Nothing here runs on quantum hardware.
* The functions taken from `quantum_rng` are deterministic 64-bit integer mixers. They are **not** a source of quantum randomness, and no statistical or cryptographic quality is claimed.
* `moonlab.wasm` is a prebuilt binary; its build from source was not reproduced here.
* `eshkol/sd_frontier.esk` is a classical Scheme/Eshkol verification companion outside the Lean 4.35.0 trust base.

The names of these upstream projects are used only for attribution and do not imply endorsement by their authors.
