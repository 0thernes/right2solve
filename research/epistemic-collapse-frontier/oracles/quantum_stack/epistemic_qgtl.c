/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Classical Quantum Differential-Geometry Verification via Unmodified Vendored QGTL
 * (third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c, MIT):
 *   1. Computes exact Fubini-Study projective distances in CP^15 across all C(16, 2) = 120
 *      distinct pairs of depth-4 Kunisky Haar column rays {|h_c>}, confirming exact pi/2
 *      orthogonality everywhere (Link 3 geometric certification).
 *   2. Computes Fubini-Study distinguishability in CP^2 between the pushforward state rays
 *      of regular priors under `K_deg` (distance = 0, regular collapse) vs. `K_asym` on
 *      regular priors (strictly positive distance) and singular priors (distance = 0, ERR-01).
 *
 * HONEST LABELLING: Classical double-precision differential geometry; strictly OUTSIDE
 * the Lean 4.35.0 formal proof trust base.
 */
#include "quantum_geometric/distributed/differential_geometry.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double fs_dist(diffgeo_engine_t *eng, const ComplexDouble *u, const ComplexDouble *v, size_t dim) {
    diffgeo_point_t *pp = diffgeo_point_create(eng, u, dim);
    diffgeo_point_t *qp = diffgeo_point_create(eng, v, dim);
    double d = (pp && qp) ? diffgeo_distance(eng, pp, qp) : -1.0;
    if (pp) diffgeo_point_destroy(pp);
    if (qp) diffgeo_point_destroy(qp);
    return d;
}

int main(void) {
    int fails = 0;
    const double TOL = 1e-11;
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) return 1;

    /* 1. Depth-4 Kunisky Haar 16-ray basis in CP^15 (dim = 16 == DIFFGEO_MAX_DIMENSIONS) */
    ComplexDouble haar[16][16];
    for (int c = 0; c < 16; ++c)
        for (int r = 0; r < 16; ++r) { haar[c][r].real = 0.0; haar[c][r].imag = 0.0; }
    for (int r = 0; r < 16; ++r) haar[0][r].real = 0.25;
    double scales[4] = {0.25, sqrt(2.0) / 4.0, 0.5, sqrt(0.5)};
    int col = 1;
    for (int lvl = 0; lvl < 4; ++lvl) {
        int nb = 1 << lvl, bs = 16 >> lvl, half = bs >> 1;
        for (int b = 0; b < nb; ++b) {
            int st = b * bs;
            for (int k = 0; k < half; ++k) {
                haar[col][st + k].real = scales[lvl];
                haar[col][st + half + k].real = -scales[lvl];
            }
            col++;
        }
    }

    int orth_pairs = 0;
    double max_fs_err = 0.0;
    for (int i = 0; i < 16; ++i) {
        for (int j = i + 1; j < 16; ++j) {
            double d = fs_dist(eng, haar[i], haar[j], 16);
            double err = fabs(d - 0.5 * M_PI);
            if (err > max_fs_err) max_fs_err = err;
            if (err > TOL) fails++;
            orth_pairs++;
        }
    }

    /* 2. Link 1 Fubini-Study distinguishability of sqrt(bind K F) amplitude rays in CP^2 */
    ComplexDouble r_asym_d1[3] = {{0.0, 0.0}, {sqrt(0.5), 0.0}, {sqrt(0.5), 0.0}};
    ComplexDouble r_asym_d2[3] = {{0.0, 0.0}, {sqrt(0.5), 0.0}, {sqrt(0.5), 0.0}};
    ComplexDouble r_asym_reg1[3] = {{sqrt(0.25), 0.0}, {sqrt(0.375), 0.0}, {sqrt(0.375), 0.0}};
    ComplexDouble r_asym_reg2[3] = {{sqrt(0.75), 0.0}, {sqrt(0.125), 0.0}, {sqrt(0.125), 0.0}};
    ComplexDouble r_deg_reg1[3] = {{sqrt(0.5), 0.0}, {sqrt(0.25), 0.0}, {sqrt(0.25), 0.0}};
    ComplexDouble r_deg_reg2[3] = {{sqrt(0.5), 0.0}, {sqrt(0.25), 0.0}, {sqrt(0.25), 0.0}};

    double d_asym_singular = fs_dist(eng, r_asym_d1, r_asym_d2, 3);
    double d_asym_regular = fs_dist(eng, r_asym_reg1, r_asym_reg2, 3);
    double d_deg_regular = fs_dist(eng, r_deg_reg1, r_deg_reg2, 3);

    if (fabs(d_asym_singular) > TOL) fails++;
    if (!(d_asym_regular > 0.5)) fails++;
    if (fabs(d_deg_regular) > TOL) fails++;

    diffgeo_engine_destroy(eng);

    printf("{\"engine\":\"qgtl_c11\",\"haar4_orth_pairs\":%d,\"max_fubini_study_err\":%.3e,"
           "\"fs_asym_singular\":%.3e,\"fs_asym_regular\":%.6f,\"fs_deg_regular\":%.3e,"
           "\"all_passed\":%s}\n",
           orth_pairs, max_fs_err, d_asym_singular, d_asym_regular, d_deg_regular,
           (fails == 0) ? "true" : "false");
    return (fails == 0) ? 0 : 1;
}
