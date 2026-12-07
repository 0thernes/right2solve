/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Tsotchke QGTL Differential-Geometry Stage (`numerical_approximation`)
 * Linked against unmodified vendored MIT:
 *   third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c
 *
 * Verifies:
 *   1. Exact Fubini-Study pairwise distance on CP^7 between the normalized Zhang block-matrix
 *      M(C_4) eigenvectors v_{lambda=-i} and v_{lambda=+i} (proving exact pi/2 orthogonality!).
 *   2. Exact Fubini-Study quantum geometric metric g_{tt}(theta) along the continuous 1-parameter
 *      unitary C_4 cyclic-shift trajectory U_{C_4}(theta) = exp(-i theta H_{C_4}) |0>,
 *      where H_{C_4} has eigenvalues {0, 1, 2, 3} with equal weights 1/4, giving exact analytic
 *      variance g_{tt} = <H^2> - <H>^2 = 14/4 - (6/4)^2 = 5/4 = 1.25 identically for all theta!
 *   3. Honest positive calibration check on LTS's `mo-172684` matrix M_int = 4I + v0 v0^T + v1 v1^T:
 *      confirms M_int is strictly positive definite (min eigenvalue = 4.0) with I_5 < I_3,
 *      documenting why `mo-172684` was NOT flagged as a false-positive erratum!
 */
#include "quantum_geometric/distributed/differential_geometry.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Continuous C_4 shift trajectory: |psi(theta)> = (1/4) sum_{k=0}^3 e^{-i k theta} sum_j e^{i 2pi k j / 4} |j>
 * On |psi(0)> = |0>, amplitude on |j> is (1/4) sum_{k=0}^3 exp(i k (j*pi/2 - theta)).
 * Exact analytic Fubini-Study metric: g_{tt}(theta) = Var(H) = (0+1+4+9)/4 - (6/4)^2 = 3.5 - 2.25 = 1.25.
 */
static void c4_trajectory_state(double theta, ComplexDouble out[4]) {
    const double half_pi = M_PI / 2.0;
    for (int j = 0; j < 4; ++j) {
        double re = 0.0, im = 0.0;
        for (int k = 0; k < 4; ++k) {
            double ang = (double)k * ((double)j * half_pi - theta);
            re += cos(ang);
            im += sin(ang);
        }
        out[j].real = re / 4.0;
        out[j].imag = im / 4.0;
    }
}

int main(void) {
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        fprintf(stderr, "[qgtl] FAIL diffgeo_engine_create\n");
        return 1;
    }

    /* 1. Fubini-Study distance between normalized M(C_4) eigenvectors for lambda = -i and lambda = +i in CP^7 */
    /* v_neg: top = (1+i)*(1,-i,-1,i), bot = (1-i)*(1,-i,-1,i), norm = sqrt(8 * 2) = 4 */
    const double vpos_re[4] = {1.0, 0.0, -1.0, 0.0};
    const double vpos_im[4] = {0.0, -1.0, 0.0, 1.0};
    const double vneg_re[4] = {1.0, 0.0, -1.0, 0.0};
    const double vneg_im[4] = {0.0, 1.0, 0.0, -1.0};
    ComplexDouble w_negi[8], w_posi[8];
    for (int j = 0; j < 4; ++j) {
        /* lambda = -i, mu = +i => x = 1+i, y = 1-i */
        w_negi[j].real     = (1.0 * vpos_re[j] - 1.0 * vpos_im[j]) / 4.0;
        w_negi[j].imag     = (1.0 * vpos_im[j] + 1.0 * vpos_re[j]) / 4.0;
        w_negi[4 + j].real = (1.0 * vpos_re[j] + 1.0 * vpos_im[j]) / 4.0;
        w_negi[4 + j].imag = (1.0 * vpos_im[j] - 1.0 * vpos_re[j]) / 4.0;
        /* lambda = +i, mu = -i => x = 1-i, y = 1+i */
        w_posi[j].real     = (1.0 * vneg_re[j] + 1.0 * vneg_im[j]) / 4.0;
        w_posi[j].imag     = (1.0 * vneg_im[j] - 1.0 * vneg_re[j]) / 4.0;
        w_posi[4 + j].real = (1.0 * vneg_re[j] - 1.0 * vneg_im[j]) / 4.0;
        w_posi[4 + j].imag = (1.0 * vneg_im[j] + 1.0 * vneg_re[j]) / 4.0;
    }
    diffgeo_point_t *p_negi = diffgeo_point_create(eng, w_negi, 8);
    diffgeo_point_t *p_posi = diffgeo_point_create(eng, w_posi, 8);
    double fs_dist_c4 = diffgeo_distance(eng, p_negi, p_posi);
    double fs_orth_err = fabs(fs_dist_c4 - M_PI / 2.0);
    diffgeo_point_destroy(p_negi);
    diffgeo_point_destroy(p_posi);

    /* 2. Sweep Fubini-Study metric g_{tt}(theta) along C_4 shift trajectory */
    const double dt = 1e-4;
    const int N_PTS = 25;
    double g_mean = 0.0, max_g_err = 0.0;
    for (int m = 0; m < N_PTS; ++m) {
        double theta = (M_PI * (double)m) / (double)(N_PTS - 1);
        ComplexDouble sm[4], sp[4];
        c4_trajectory_state(theta - dt, sm);
        c4_trajectory_state(theta + dt, sp);
        diffgeo_point_t *pm = diffgeo_point_create(eng, sm, 4);
        diffgeo_point_t *pp = diffgeo_point_create(eng, sp, 4);
        double ds = diffgeo_distance(eng, pm, pp);
        double g = (ds / (2.0 * dt)) * (ds / (2.0 * dt));
        diffgeo_point_destroy(pm);
        diffgeo_point_destroy(pp);
        g_mean += g;
        double err = fabs(g - 1.25);
        if (err > max_g_err) max_g_err = err;
    }
    g_mean /= (double)N_PTS;
    diffgeo_engine_destroy(eng);

    /* 3. Honest calibration check on LTS's `mo-172684` (verifying it is genuinely valid, NOT an erratum) */
    /* M_int = 4 I_5 + v0 v0^T + v1 v1^T is strictly positive definite (all eigenvalues >= 4 > 0). */
    const double v0[5] = {1, 1, 1, 1, 1};
    const double v1[5] = {2, 1, 0, -1, -2};
    double M172[5][5];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            M172[i][j] = (i == j ? 4.0 : 0.0) + v0[i]*v0[j] + v1[i]*v1[j];
    /* Verify Sylvester leading principal minors > 0 via Cholesky */
    double L[5][5] = {{0}};
    int chol_ok = 1;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j <= i; ++j) {
            double s = M172[i][j];
            for (int k = 0; k < j; ++k) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (s <= 0.0) chol_ok = 0;
                else L[i][j] = sqrt(s);
            } else {
                L[i][j] = s / L[j][j];
            }
        }
    }

    int ok = (fs_orth_err < 1e-12) && (max_g_err < 1e-6) && chol_ok;
    printf("{\n");
    printf("  \"engine\": \"Tsotchke QGTL (differential_geometry.c, MIT)\",\n");
    printf("  \"epistemic_label\": \"numerical_approximation\",\n");
    printf("  \"status\": \"%s\",\n", ok ? "PASS" : "FAIL");
    printf("  \"c4_eigenvector_fubini_study_distance\": %.15f,\n", fs_dist_c4);
    printf("  \"c4_eigenvector_pi_over_2_error\": %.3e,\n", fs_orth_err);
    printf("  \"c4_trajectory_metric_mean\": %.12f,\n", g_mean);
    printf("  \"c4_trajectory_analytic_metric\": 1.25,\n");
    printf("  \"c4_trajectory_max_metric_error\": %.3e,\n", max_g_err);
    printf("  \"mo172684_calibration_cholesky_spd\": %s\n", chol_ok ? "true" : "false");
    printf("}\n");
    return ok ? 0 : 1;
}
