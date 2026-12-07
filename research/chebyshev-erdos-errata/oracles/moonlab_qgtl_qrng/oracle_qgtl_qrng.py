"""
Independent QGTL (qgtl-geometry.dll) + Deterministic Seeded-RNG (seeded-rng.dll) Oracle.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
License: Apache-2.0

Computes:
1. Exact Fubini-Study quantum metric g_{mu,nu} and Berry curvature Omega_{mu,nu} on
   the 2-parameter (beta, phi) k-AP-penalty Gibbs state manifold for BOTH k = 3 and k = 4
   at N = 8 and N = 10 (at exact beta = ln 2 so Gibbs weights 2^{-E_k(S)} are exact rationals),
   cross-checked against exact Python `fractions.Fraction` variance/covariance to < 1e-11,
   plus a global-phase gauge-invariance control (< 1e-11).
2. Cross-process deterministic reproducibility of `seeded-rng.dll` (labeled honestly as a
   deterministic seeded PRNG C-ABI library, NOT hardware quantum randomness), driving
   256 deterministic property tests of the Chebyshev-Lucas trace sum law.
"""
from __future__ import annotations

import ctypes as C
import hashlib
import itertools
import json
import math
import pathlib
import subprocess
import sys
from fractions import Fraction

PORTFOLIO = pathlib.Path(r"Z:\Tools\eshkol\_review_20261130\portfolio")


class ComplexD(C.Structure):
    _fields_ = [("real", C.c_double), ("imag", C.c_double)]


def bind(lib, name, restype, argtypes):
    fn = getattr(lib, name)
    fn.restype = restype
    fn.argtypes = argtypes
    return fn


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def draw_seeded_bytes(seed: str, nbytes: int = 512) -> bytes:
    lib = C.CDLL(str(PORTFOLIO / "seeded-rng.dll"))
    init = bind(lib, "qrng_init", C.c_int, [C.POINTER(C.c_void_p), C.c_void_p, C.c_size_t])
    draw = bind(lib, "qrng_bytes", C.c_int, [C.c_void_p, C.c_void_p, C.c_size_t])
    free = bind(lib, "qrng_free", None, [C.c_void_p])

    ctx = C.c_void_p()
    seed_buf = C.create_string_buffer(seed.encode("utf-8"))
    out_buf = C.create_string_buffer(nbytes)
    assert init(C.byref(ctx), seed_buf, len(seed)) == 0
    try:
        assert draw(ctx, out_buf, nbytes) == 0
    finally:
        free(ctx)
    return out_buf.raw


def run_qgtl_gibbs_manifold(n: int, k: int) -> dict:
    # Enumerate all nontrivial k-term APs inside {0, ..., n-1}
    aps = [
        tuple(a + j * d for j in range(k))
        for a in range(n)
        for d in range(1, n)
        if a + (k - 1) * d < n
    ]
    ap_masks = []
    for ap in aps:
        m = 0
        for x in ap:
            m |= 1 << x
        ap_masks.append(m)

    dim = 1 << n
    energies = []
    sizes = []
    for mask in range(dim):
        sizes.append(mask.bit_count())
        e = 0
        for am in ap_masks:
            if (mask & am) == am:
                e += 1
        energies.append(e)

    # Exact Gibbs distribution at beta = ln 2 => weights = 2^{-E(S)}
    weights = [Fraction(1, 1 << e) for e in energies]
    Z = sum(weights)
    probs = [w / Z for w in weights]

    def mean_exact(vals):
        return sum(p * v for p, v in zip(probs, vals))

    e_mean = mean_exact(energies)
    k_mean = mean_exact(sizes)
    var_e = mean_exact([(x - e_mean) ** 2 for x in energies])
    var_k = mean_exact([(x - k_mean) ** 2 for x in sizes])
    cov_ek = mean_exact([(x - e_mean) * (y - k_mean) for x, y in zip(energies, sizes)])

    exact_metric = [var_e / 4, Fraction(0), Fraction(0), var_k]
    exact_berry = [Fraction(0), cov_ek, -cov_ek, Fraction(0)]

    state = (ComplexD * dim)(*[ComplexD(math.sqrt(float(p)), 0.0) for p in probs])
    d_beta = [ComplexD(-float(v - e_mean) * a.real / 2.0, 0.0) for v, a in zip(energies, state)]
    d_phi = [ComplexD(0.0, float(sz) * a.real) for sz, a in zip(sizes, state)]
    d_gauge = [ComplexD(0.0, a.real) for a in state]

    lib = C.CDLL(str(PORTFOLIO / "qgtl-geometry.dll"))
    create = bind(lib, "diffgeo_engine_create", C.c_void_p, [])
    destroy = bind(lib, "diffgeo_engine_destroy", None, [C.c_void_p])
    sig = [C.c_void_p, C.POINTER(ComplexD), C.c_size_t, C.POINTER(ComplexD), C.c_size_t, C.POINTER(C.c_double)]
    fs = bind(lib, "diffgeo_compute_fubini_study", C.c_bool, sig)
    berry = bind(lib, "diffgeo_compute_berry_curvature", C.c_bool, sig)

    eng = create()
    assert eng, "diffgeo_engine_create failed"
    try:
        derivs = (ComplexD * (2 * dim))(*(d_beta + d_phi))
        g_out = (C.c_double * 4)()
        b_out = (C.c_double * 4)()
        assert fs(eng, state, dim, derivs, 2, g_out)
        assert berry(eng, state, dim, derivs, 2, b_out)
        metric = list(g_out)
        curv = list(b_out)

        g_derivs = (ComplexD * (2 * dim))(*(d_beta + d_gauge))
        gg_out = (C.c_double * 4)()
        gb_out = (C.c_double * 4)()
        assert fs(eng, state, dim, g_derivs, 2, gg_out)
        assert berry(eng, state, dim, g_derivs, 2, gb_out)
        gauge_metric = list(gg_out)
        gauge_berry = list(gb_out)
    finally:
        destroy(eng)

    max_err = max(abs(u - float(v)) for u, v in zip(metric + curv, exact_metric + exact_berry))
    gauge_err = max(abs(x) for x in gauge_metric[1:] + gauge_berry)
    assert max_err < 1e-11, f"QGTL exact error too large: {max_err}"
    assert gauge_err < 1e-11, f"QGTL gauge invariance error too large: {gauge_err}"

    return {
        "n": n,
        "k": k,
        "dimension": dim,
        "num_aps": len(aps),
        "r_k_n": max(sz for sz, e in zip(sizes, energies) if e == 0),
        "fubini_study_metric": metric,
        "berry_curvature": curv,
        "exact_metric_str": [str(x) for x in exact_metric],
        "exact_berry_str": [str(x) for x in exact_berry],
        "max_exact_error": max_err,
        "gauge_control_max_error": gauge_err,
    }


def cheb_sum_mod(p: int, m: int) -> int:
    acc = 0
    for x in range(p):
        if m == 0:
            val = 2 % p
        else:
            a, b = 2 % p, x % p
            for _ in range(m - 1):
                a, b = b, (x * b - a) % p
            val = b
        acc = (acc + val) % p
    return acc


def main() -> None:
    if len(sys.argv) == 3 and sys.argv[1] == "--seed-hash":
        print(hashlib.sha256(draw_seeded_bytes(sys.argv[2], 512)).hexdigest())
        return

    manifolds = [
        run_qgtl_gibbs_manifold(8, 3),
        run_qgtl_gibbs_manifold(8, 4),
        run_qgtl_gibbs_manifold(10, 3),
        run_qgtl_gibbs_manifold(10, 4),
    ]

    # Deterministic seeded-rng cross-process check
    seeds = ["lts-cheb-erdos-seed-a", "lts-cheb-erdos-seed-a", "lts-cheb-erdos-seed-b"]
    hashes = [
        subprocess.check_output([sys.executable, __file__, "--seed-hash", s], text=True).strip()
        for s in seeds
    ]
    assert hashes[0] == hashes[1], "Seeded RNG failed deterministic repeatability"
    assert hashes[0] != hashes[2], "Seeded RNG collision across distinct seeds"

    # Use deterministic seeded byte stream to drive 256 randomized Chebyshev trace checks
    raw = draw_seeded_bytes("lts-cheb-property-stream-v1", 512)
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    prop_mismatches = 0
    for i in range(256):
        p = odd_primes[raw[2 * i] % len(odd_primes)]
        m = raw[2 * i + 1]
        got = cheb_sum_mod(p, m)
        pred = ((-1 if m % (p - 1) == 0 else 0) + (1 if m % (p + 1) == 0 else 0)) % p
        if got != pred:
            prop_mismatches += 1
    assert prop_mismatches == 0

    report = {
        "engine": "qgtl_geometry_dll_and_seeded_rng_dll",
        "rng_epistemic_label": "deterministic_seeded_prng_c_abi_not_hardware_qrng",
        "dll_sha256": {
            "qgtl-geometry.dll": sha256_file(PORTFOLIO / "qgtl-geometry.dll"),
            "seeded-rng.dll": sha256_file(PORTFOLIO / "seeded-rng.dll"),
        },
        "qgtl_manifolds": manifolds,
        "seeded_rng_reproducibility": {
            "seeds": seeds,
            "outputs_sha256": hashes,
            "deterministic_match": hashes[0] == hashes[1],
            "distinct_seed_separation": hashes[0] != hashes[2],
            "chebyshev_property_trials": 256,
            "chebyshev_property_mismatches": prop_mismatches,
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
