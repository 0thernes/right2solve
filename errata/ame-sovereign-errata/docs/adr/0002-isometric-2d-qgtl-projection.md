# ADR-0002: Isometric 2-Plane Gram–Schmidt Projection for Unmodified QGTL Differential Geometry

- **Date:** 2026-12-06
- **Status:** Accepted
- **Author:** Alexander Stephen Donahue

## Context

`third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c` enforces an upstream compile-time constant `DIFFGEO_MAX_DIMENSIONS = 16`, whereas the 6-qubit state $|W_5\rangle$ lives in $\mathbb{C}^{64}$ ($\mathbb{C}P^{63}$).

## Decision

Keep `third_party/qgtl/` 100% unmodified and link `stack/ame_qgtl.c` against it via a minimal local `stack/cblas_shim/cblas.h`. For any pair of states $(|\psi\rangle, |\phi\rangle)$ in $\mathbb{C}^{64}$ (all $\binom{19}{2} = 171$ Knill–Laflamme rays and the geodesic curve $|\gamma(\theta)\rangle = \cos\theta|W_5\rangle + \sin\theta|Z_0 W_5\rangle$), apply an exact unitary Gram–Schmidt isometry onto the spanned 2-plane $\mathbb{C}^2$ (`dim = 2 <= 16`) before calling QGTL's Fubini–Study distance and metric routines.

## Consequences

- Zero patches to vendored upstream QGTL code (`third_party/qgtl/` remains byte-identical to upstream).
- Inner products, Fubini–Study distances, and geodesic metric tensor $g_{\theta\theta} = 1/4$ are preserved with zero projection approximation error (`max_orth_dev = 0.0`, `geodesic_max_g_tt_err = 7.903e-08`).
