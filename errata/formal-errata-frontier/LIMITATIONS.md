<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations & Real-vs-Metaphor Boundaries (`LIMITATIONS.md`)

To preserve strict scientific honesty (Build Standard R6 / Playbook v1.3), every scope limitation and non-claim of this project is explicitly stated below:

## 1. Open Mathematical Conjectures NOT Claimed
- **0 / 1,900 grand open conjectures retired.** None of the seven Clay Millennium Problems, Hilbert's 12th Problem, the Black Hole Final State Conjecture, general Manin's Conjecture, the general Bost Conjecture, general Zauner's Conjecture, or the minimal 3D holyhedron face count are claimed resolved.
- **Link 1 (`E1`):** Proves order-invariant first-order collapse for **treewidth-0 (edgeless)** colored graphs across all $c, q, n, \mathrm{ord}$. Does **not** prove general bounded treewidth $k \ge 1$ (Grohe–Schwentick).
- **Link 3 (`E4`):** Proves exact anticanonical point counting and linear growth bounds for the smooth degree-1 Fano curve $\mathbb{P}^1 \subset \mathbb{P}^2$ ($n=2, d=1$), **not** higher-dimensional Fano hypersurfaces.
- **Link 4 (`E5`):** Proves finite $T_1$ discreteness and connected cardinality $\le 1$ (obstructing finite indiscrete models such as `TwoPt`), **not** the infinite-dimensional operator-algebraic Bost Conjecture.
- **Link 5 (`E6`):** Constructs a 2D punctured polygonal face witness repairing the operator-precedence vacuity bug; does **not** construct a 3D holyhedron or lower Hatch's 492-face upper bound.
- **Link 7 (`E9`):** Proves qubit ($d=2$) and Hesse qutrit ($d=3$) SIC-POVMs and the algebraic Cauchy–Schwarz purity floor; does **not** resolve Zauner's Conjecture for general $d$.

## 2. Real vs. Metaphor Boundaries in Computational Components
- **Tsotchke `quantum_rng` is NOT physical quantum hardware:** Despite upstream constant names (`QRNG_PLANCK`, `QRNG_HEISENBERG`, `hadamard_mix`), `third_party/quantum_rng` is an ordinary deterministic classical 64-bit integer mixer. Our pre-registered control explicitly tests and confirms statistical equivalence to standard `xorshift64*`.
- **Moonlab WASM & QGTL are `numerical_approximation`:** Both execute classical IEEE-754 double-precision linear algebra / differential geometry on a standard CPU. They provide independent numerical corroboration strictly **outside** the Lean 4.35.0 formal proof trust base.
- **Eshkol, Rust, Zig, C11+ASM, C++20, and Python are independent differential oracles:** They verify exact integer arithmetic and lexing independently of Lean, but all universal mathematical proof guarantees rest solely on the six Lean 4.35.0 kernels.

## 3. Snapshot & Review Boundaries
- **Temporal Pin:** All Left to Solve findings (`E1`–`E9`) are pinned to `open-math-agents` commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319` and `wiki.lefttosolve.com` commit `bbb6516520f25cab040f7d79443838f3ec29202c` (captured 2026-12-06). Upstream maintainers may later patch or retract audited files.
- **No Peer Review:** This repository and companion monograph represent independent research (**not peer reviewed**; have not undergone journal peer review).
- **AI Assistance Disclosure:** AI coding and proof-engineering tools assisted in forensic scripting, Lean proof engineering, polyglot implementation, and manuscript drafting under full human supervision; every theorem is machine-checked across six independent kernels and every test output is freshly reproduced from disk.
