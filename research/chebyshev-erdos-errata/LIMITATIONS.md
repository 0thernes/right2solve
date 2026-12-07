# Limitations, Scope Boundaries, and Real-vs-Metaphor Accounting

Transparency about what our proofs and audits **do** and **do not** establish is a core integrity requirement.

## 1. Epistemic Boundaries of Formal Proofs
- **No Claim to Solve Open Grand Conjectures:** We do **not** claim to prove Erdős #142, the Agoh–Giuga conjecture, the Signed-Giuga (`mse-2615963`) conjecture in full generality, or Eden's conjecture. Our kernel-checked theorems refute specific false merged LTS hypotheses (`Erdos142.R8.H2`, `R20.H2`, `R21.H2`), formally separate a weak third-party definition (`Eval-stack` Variant 3), and prove strictly stronger unconditional obstructions ($r \ge 28$ for even `mse-2615963`, $k \ge 2$ even and $\omega(n) \ge 4{,}097$ for $3 \mid n$ odd strong Giuga numbers).
- **Zero-Mathlib Self-Contained Definitions:** Our Lean 4.35.0 modules intentionally avoid Mathlib so all 37 theorems can be exported and independently checked by six external kernels with **zero `Classical.choice`**. Exact line-by-line fidelity mappings between our self-contained structures and LTS's Mathlib statements are documented in [lean/STATEMENT_FIDELITY.md](lean/STATEMENT_FIDELITY.md).
- **Asymptotic `R21.H2` Reduction:** `erdos142_R21_H2_refutation_from_ratio_growth` is kernel-checked conditional on unbounded ratio growth $r_k(N)/r_3(N) \to \infty$; we do not re-formalize Kelley–Meka (2023) or Rankin (1961) in Lean 4, and explicitly cite those published theorems as external literature inputs.

## 2. Computational & Hardware-Boundary Disclosures (Real vs. Metaphor)
- **Agoh–Giuga `332,385` Bound vs. Lean `4,097` Bound:** $\omega(n) \ge 4{,}097$ is **kernel-checked** in Lean 4 across 6 kernels; $\omega(n) \ge 332{,}385$ is **certificate-checked** via two independent compiled native implementations (Safe Rust `#![forbid(unsafe_code)]` and C++20 `__int128`) performing exact prime sieving up to $p \le 10^7$ and exact integer harmonic upper-bounding. The two epistemic tiers are never conflated.
- **Seeded-RNG DLL (`seeded-rng.dll`):** Invoked as a deterministic, cross-process SHA-256-reproducible C-ABI PRNG for randomized property-testing trials (`256` Chebyshev trials, 0 mismatches). It is explicitly labeled `deterministic_seeded_prng_c_abi_not_hardware_qrng` in code, JSON receipts, and the paper—it is **not** a physical quantum random number generator.
- **Moonlab WASM & QGTL Geometry:** Moonlab performs exact classical simulation of Grover amplitude amplification over the exact AP-free indicator oracle on $N \le 10$ (agreement to $6.75 \times 10^{-14}$ with exact analytical $\sin^2((2t+1)\theta)$), and QGTL computes exact Fubini–Study metric and Berry curvature tensors on AP-free Gibbs manifolds (agreement to $4.07 \times 10^{-13}$ with exact `Fraction` moments). Neither claims quantum supremacy or physical quantum hardware execution.

## 3. Forensic Audit Scope & Negative Controls
- **Commit-Pinned Snapshot:** All LTS counts are pinned to `lefttosolve2/open-math-agents` commit `bbb6516520f25cab040f7d79443838f3ec29202c` and live API snapshots captured on 2026-12-06. Upstream maintainers may fix bugs or retract branches after that commit.
- **Verified Negative Controls (No False Accusations):**
  - `native_decide`: 0 executable uses across all 110,747 files (all raw grep hits were comments).
  - `Eval-stack/edens-conjecture` `MainProof`: legitimate formal refutation of Variants 1, 2, and 4 (our separation applies strictly to Variant 3 `EmbeddedStrange`).
  - `mse-2392150` and `opg-maceachen-conjecture`: independently verified to have no counterexamples in our search range and excluded from errata accusations.
- **Peer Review Status:** This manuscript and repository have **not** undergone formal journal peer review.
