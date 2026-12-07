/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Tsotchke QGTL Differential-Geometry Stage for lts-formal-errata-frontier:
 * Linked against unmodified vendored MIT
 *   `third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c`.
 *
 * Computes exact Fubini-Study projective Hilbert-space geometry on Link 7 (`E9`):
 *   1. All 6 pairwise Fubini-Study geodesic distances among the 4 Qubit (d=2) SIC-POVM
 *      rays in CP^1: exact value arccos(1/sqrt(3)) = 0.9553166181245093 rad.
 *   2. All 36 pairwise Fubini-Study geodesic distances among the 9 Hesse Qutrit (d=3)
 *      SIC-POVM rays in CP^2: exact value arccos(1/2) = pi/3 = 1.0471975511965976 rad.
 *   3. Continuous Fubini-Study quantum metric g_{tt}(theta) = 1/4 along a Bloch great-circle
 *      geodesic connecting qubit SIC vertices via QGTL finite differences.
 *
 * HONEST LABELLING: `numerical_approximation` (IEEE-754 float64 differential geometry via QGTL;
 * NOT quantum hardware and OUTSIDE the Lean 4.35.0 formal proof trust base).
 */
#include "quantum_geometric/distributed/differential_geometry.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static ComplexDouble eis_to_cd(int a, int b) {
    /* omega = -1/2 + i*sqrt(3)/2 */
    const double s3_2 = sqrt(3.0) * 0.5;
    ComplexDouble z;
    z.real = (double)a - 0.5 * (double)b;
    z.imag = s3_2 * (double)b;
    return z;
}

int main(void) {
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        fprintf(stderr, "[qgtl] FAIL diffgeo_engine_create\n");
        return 1;
    }

    /* 1. Qubit (d=2) SIC-POVM tetrahedron in CP^1 */
    const double inv_s3 = 1.0 / sqrt(3.0);
    const double thetas[4] = {
        acos(inv_s3), acos(-inv_s3), acos(-inv_s3), acos(inv_s3)
    };
    const double phis[4] = {
        M_PI / 4.0, -M_PI / 4.0, 3.0 * M_PI / 4.0, -3.0 * M_PI / 4.0
    };
    diffgeo_point_t *qpts[4];
    for (int i = 0; i < 4; ++i) {
        ComplexDouble v[2];
        v[0].real = cos(thetas[i] * 0.5);
        v[0].imag = 0.0;
        v[1].real = sin(thetas[i] * 0.5) * cos(phis[i]);
        v[1].imag = sin(thetas[i] * 0.5) * sin(phis[i]);
        qpts[i] = diffgeo_point_create(eng, v, 2);
    }

    const double q_exact = acos(inv_s3);
    double q_max_err = 0.0;
    int q_pairs = 0;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            double d = diffgeo_distance(eng, qpts[i], qpts[j]);
            double e = fabs(d - q_exact);
            if (e > q_max_err) q_max_err = e;
            q_pairs++;
        }
    }
    for (int i = 0; i < 4; ++i) diffgeo_point_destroy(qpts[i]);

    /* 2. Hesse Qutrit (d=3) SIC-POVM in CP^2 (9 fiducial rays, norm sqrt(2)) */
    const int h_re[9][3] = {
        { 0,  1, -1}, { 0,  1,  0}, { 0,  1,  1},
        {-1,  0,  1}, { 0,  0,  1}, { 1,  0,  1},
        { 1, -1,  0}, { 1,  0,  0}, { 1,  1,  0}
    };
    const int h_om[9][3] = {
        { 0,  0,  0}, { 0,  0, -1}, { 0,  0,  1},
        { 0,  0,  0}, {-1,  0,  0}, { 1,  0,  0},
        { 0,  0,  0}, { 0, -1,  0}, { 0,  1,  0}
    };
    const double inv_s2 = 1.0 / sqrt(2.0);
    diffgeo_point_t *hpts[9];
    for (int i = 0; i < 9; ++i) {
        ComplexDouble v[3];
        for (int r = 0; r < 3; ++r) {
            ComplexDouble z = eis_to_cd(h_re[i][r], h_om[i][r]);
            v[r].real = z.real * inv_s2;
            v[r].imag = z.imag * inv_s2;
        }
        hpts[i] = diffgeo_point_create(eng, v, 3);
    }

    const double h_exact = M_PI / 3.0;
    double h_max_err = 0.0;
    int h_pairs = 0;
    for (int i = 0; i < 9; ++i) {
        for (int j = i + 1; j < 9; ++j) {
            double d = diffgeo_distance(eng, hpts[i], hpts[j]);
            double e = fabs(d - h_exact);
            if (e > h_max_err) h_max_err = e;
            h_pairs++;
        }
    }
    for (int i = 0; i < 9; ++i) diffgeo_point_destroy(hpts[i]);

    /* 3. Fubini-Study metric g_{tt}(theta) = 1/4 on Bloch great circle |psi(t)> = cos(t/2)|0> + sin(t/2)|1> */
    const double dt = 1e-4;
    const int N_PTS = 21;
    double g_mean = 0.0;
    double g_max_err = 0.0;
    for (int m = 0; m < N_PTS; ++m) {
        double th = (M_PI * (double)m) / (double)(N_PTS - 1);
        ComplexDouble vm[2] = {{cos((th - dt) * 0.5), 0.0}, {sin((th - dt) * 0.5), 0.0}};
        ComplexDouble vp[2] = {{cos((th + dt) * 0.5), 0.0}, {sin((th + dt) * 0.5), 0.0}};
        diffgeo_point_t *pm = diffgeo_point_create(eng, vm, 2);
        diffgeo_point_t *pp = diffgeo_point_create(eng, vp, 2);
        double ds = diffgeo_distance(eng, pm, pp);
        double g = (ds / (2.0 * dt)) * (ds / (2.0 * dt));
        diffgeo_point_destroy(pm);
        diffgeo_point_destroy(pp);
        g_mean += g;
        double e = fabs(g - 0.25);
        if (e > g_max_err) g_max_err = e;
    }
    g_mean /= (double)N_PTS;
    diffgeo_engine_destroy(eng);

    int ok = (q_pairs == 6) && (h_pairs == 36) &&
             (q_max_err < 1e-12) && (h_max_err < 1e-12) && (g_max_err < 1e-7);

    printf("{\n");
    printf("  \"engine\": \"Tsotchke QGTL (differential_geometry.c, MIT)\",\n");
    printf("  \"epistemic_label\": \"numerical_approximation\",\n");
    printf("  \"qubit_sic_cp1\": {\n");
    printf("    \"pairs_verified\": %d,\n", q_pairs);
    printf("    \"exact_geodesic_rad\": %.15f,\n", q_exact);
    printf("    \"max_abs_error\": %.3e\n", q_max_err);
    printf("  },\n");
    printf("  \"hesse_qutrit_sic_cp2\": {\n");
    printf("    \"pairs_verified\": %d,\n", h_pairs);
    printf("    \"exact_geodesic_rad\": %.15f,\n", h_exact);
    printf("    \"max_abs_error\": %.3e\n", h_max_err);
    printf("  },\n");
    printf("  \"bloch_geodesic_metric\": {\n");
    printf("    \"points_sampled\": %d,\n", N_PTS);
    printf("    \"g_tt_mean\": %.12f,\n", g_mean);
    printf("    \"g_tt_exact\": 0.25,\n");
    printf("    \"max_abs_error\": %.3e\n", g_max_err);
    printf("  },\n");
    printf("  \"status\": \"%s\"\n", ok ? "PASS" : "FAIL");
    printf("}\n");
    return ok ? 0 : 1;
}
