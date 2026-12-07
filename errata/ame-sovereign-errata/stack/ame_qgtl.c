/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Stage 2 of the Classical Quantum-Information Demonstration:
 * Fubini-Study Quantum Geometric Tensor / Knill-Laflamme Error-Ray Geometry via QGTL
 * (linked against unmodified vendored MIT
 *  third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c).
 *
 * Computes on our Lean-verified 6-qubit AME(6, 2) 5-wheel state |W_5> in CP^63:
 *   1. Exact Fubini-Study distance matrix over the 19-ray weight-<=1 Pauli Knill-Laflamme
 *      error basis {|W_5>, X_q|W_5>, Y_q|W_5>, Z_q|W_5>} (q = 0..5) in CP^63, confirming
 *      exact pi/2 orthogonality across all C(19, 2) = 171 distinct pairs! (Direct geometric
 *      manifestation of the [[6, 0, 4]]_2 pure QECC distance d = 4 > 2.)
 *   2. Exact Fubini-Study quantum metric velocity g_{theta,theta}(theta) along the local
 *      Pauli geodesic |psi(theta)> = exp(-i (theta/2) X_0) |W_5>, confirming constant
 *      analytic metric g_{tt} = 1/4 (Quantum Fisher Information F_Q = 1, since <X_0> = 0).
 *
 * HONEST LABELLING: Classical double-precision differential geometry computation;
 * NOT quantum hardware and NOT inside the Lean 4.35.0 formal proof trust base.
 */
#include "quantum_geometric/distributed/differential_geometry.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static const int W5_EDGES[10][2] = {
    {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
    {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
};

static double w5_amp(int x) {
    int parity = 0;
    for (int e = 0; e < 10; ++e) {
        parity ^= ((x >> W5_EDGES[e][0]) & 1) & ((x >> W5_EDGES[e][1]) & 1);
    }
    return parity == 0 ? 0.125 : -0.125;
}

static void make_pauli_ray(int q, int kind, ComplexDouble out[64]) {
    /* kind: 0 = I, 1 = X_q, 2 = Y_q, 3 = Z_q */
    for (int x = 0; x < 64; ++x) {
        double a = w5_amp(x);
        if (kind == 0) {
            out[x].real = a;
            out[x].imag = 0.0;
        } else if (kind == 1) {
            out[x].real = w5_amp(x ^ (1 << q));
            out[x].imag = 0.0;
        } else if (kind == 2) {
            /* Y|0> = i|1>, Y|1> = -i|0> => (Y psi)(x) = i (-1)^{x_q} psi(x ^ 2^q) */
            double sgn = ((x >> q) & 1) ? 1.0 : -1.0;
            out[x].real = 0.0;
            out[x].imag = sgn * w5_amp(x ^ (1 << q));
        } else {
            double sgn = ((x >> q) & 1) ? -1.0 : 1.0;
            out[x].real = sgn * a;
            out[x].imag = 0.0;
        }
    }
}

static void local_x0_geodesic(double theta, ComplexDouble out[64]) {
    double c = cos(0.5 * theta);
    double s = sin(0.5 * theta);
    for (int x = 0; x < 64; ++x) {
        out[x].real = c * w5_amp(x);
        out[x].imag = -s * w5_amp(x ^ 1);
    }
}

/* Isometric Gram-Schmidt reduction of any pair (u, v) in C^64 into C^2 (dim = 2 <= DIFFGEO_MAX_DIMENSIONS=16),
 * preserving |<u, v>|, ||u||, and ||v|| identically so unmodified QGTL diffgeo_distance computes exact CP^63 distance. */
static double qgtl_fubini_study_pair(diffgeo_engine_t *eng, const ComplexDouble u[64], const ComplexDouble v[64]) {
    double nu2 = 0.0, nv2 = 0.0;
    double ip_re = 0.0, ip_im = 0.0;
    for (int i = 0; i < 64; ++i) {
        nu2 += u[i].real * u[i].real + u[i].imag * u[i].imag;
        nv2 += v[i].real * v[i].real + v[i].imag * v[i].imag;
        ip_re += u[i].real * v[i].real + u[i].imag * v[i].imag;
        ip_im += u[i].real * v[i].imag - u[i].imag * v[i].real;
    }
    double nu = sqrt(nu2);
    double c_re = ip_re / nu;
    double c_im = ip_im / nu;
    double perp2 = nv2 - (c_re * c_re + c_im * c_im);
    if (perp2 < 0.0) perp2 = 0.0;
    ComplexDouble p2[2] = {{nu, 0.0}, {0.0, 0.0}};
    ComplexDouble q2[2] = {{c_re, c_im}, {sqrt(perp2), 0.0}};
    diffgeo_point_t *pp = diffgeo_point_create(eng, p2, 2);
    diffgeo_point_t *qp = diffgeo_point_create(eng, q2, 2);
    double d = (pp && qp) ? diffgeo_distance(eng, pp, qp) : -1.0;
    if (pp) diffgeo_point_destroy(pp);
    if (qp) diffgeo_point_destroy(qp);
    return d;
}

int main(void) {
    int fails = 0;
    const double TOL = 1e-12;
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        fprintf(stderr, "[qgtl] FAIL diffgeo_engine_create\n");
        return 1;
    }

    /* 1. Knill-Laflamme 19-ray Fubini-Study orthogonality in CP^63 */
    ComplexDouble rays[19][64];
    make_pauli_ray(0, 0, rays[0]);
    int idx = 1;
    for (int q = 0; q < 6; ++q) {
        for (int kind = 1; kind <= 3; ++kind) {
            make_pauli_ray(q, kind, rays[idx++]);
        }
    }

    int orth_pairs = 0;
    double max_orth_dev = 0.0;
    for (int a = 0; a < 19; ++a) {
        for (int b = a + 1; b < 19; ++b) {
            double d = qgtl_fubini_study_pair(eng, rays[a], rays[b]);
            double dev = fabs(d - M_PI / 2.0);
            if (dev < TOL) orth_pairs++;
            if (dev > max_orth_dev) max_orth_dev = dev;
        }
    }
    if (orth_pairs != 171 || max_orth_dev > TOL) fails++;

    /* 2. Fubini-Study metric g_{tt}(theta) along exp(-i (theta/2) X_0) |W_5> (21 points in [0, pi]) */
    const double dt = 1e-4;
    double max_metric_err = 0.0;
    double thetas[21], g_num[21];
    for (int m = 0; m < 21; ++m) {
        thetas[m] = (M_PI * (double)m) / 20.0;
        ComplexDouble vm[64], vp[64];
        local_x0_geodesic(thetas[m] - dt, vm);
        local_x0_geodesic(thetas[m] + dt, vp);
        double ds = qgtl_fubini_study_pair(eng, vm, vp);
        double speed = ds / (2.0 * dt);
        g_num[m] = speed * speed;
        double err = fabs(g_num[m] - 0.25);
        if (err > max_metric_err) max_metric_err = err;
    }
    if (max_metric_err > 1e-6) fails++;

    diffgeo_engine_destroy(eng);

    FILE *fp = fopen("results/qgtl_ame6_metric_report.json", "wb");
    if (!fp) fp = fopen("../results/qgtl_ame6_metric_report.json", "wb");
    if (fp) {
        fprintf(fp, "{\n  \"engine\": \"qgtl-diffgeo\",\n");
        fprintf(fp, "  \"honest_label\": \"Classical double-precision Fubini-Study geometry (outside Lean proof base)\",\n");
        fprintf(fp, "  \"state\": \"AME(6, 2) W_5 5-wheel graph state in CP^63\",\n");
        fprintf(fp, "  \"error_basis_rays\": 19,\n  \"orth_pairs\": %d,\n", orth_pairs);
        fprintf(fp, "  \"max_orth_dev\": %.3e,\n", max_orth_dev);
        fprintf(fp, "  \"geodesic_analytic_g_tt\": 0.25,\n");
        fprintf(fp, "  \"geodesic_max_g_tt_err\": %.3e,\n", max_metric_err);
        fprintf(fp, "  \"samples\": [\n");
        for (int m = 0; m < 21; ++m) {
            fprintf(fp, "    {\"theta\": %.6f, \"g_tt_qgtl\": %.10f, \"g_tt_analytic\": 0.25}%s\n",
                    thetas[m], g_num[m], (m < 20) ? "," : "");
        }
        fprintf(fp, "  ],\n  \"all_passed\": %s\n}\n", fails == 0 ? "true" : "false");
        fclose(fp);
    }
    printf("{\"engine\":\"qgtl-diffgeo\",\"orth_pairs\":%d,\"max_orth_dev\":%.3e,"
           "\"geodesic_max_g_tt_err\":%.3e,\"all_passed\":%s}\n",
           orth_pairs, max_orth_dev, max_metric_err, fails == 0 ? "true" : "false");
    return fails == 0 ? 0 : 1;
}
