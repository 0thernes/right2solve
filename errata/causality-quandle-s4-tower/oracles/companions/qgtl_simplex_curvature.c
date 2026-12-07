/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Classical QGTL Differential-Geometry Companion (strictly OUTSIDE the Lean 4.35 trust base).
 * Uses vendored MIT QGTL (`differential_geometry.c`) to measure Fubini-Study geodesic distance
 * on the projective quandle-coloring probability manifold between H#H and L_m for D_5 vs S_4.
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#include "quantum_geometric/distributed/differential_geometry.h"

int main(void) {
    diffgeo_config_t cfg = diffgeo_default_config();
    cfg.manifold_type = MANIFOLD_PROJECTIVE_HILBERT;
    cfg.metric_type = METRIC_FUBINI_STUDY;
    cfg.enable_gpu = false;

    diffgeo_engine_t* eng = diffgeo_engine_create_with_config(&cfg);
    if (!eng) {
        fprintf(stderr, "QGTL engine creation failed\n");
        return 1;
    }

    /* Probability amplitudes |psi> = (sqrt(p_nonbranch), sqrt(p_branch)) on CP^1:
     * For D_5 (metabelian): p_branch = 0 for BOTH H#H (220) and L_1 (220) -> identical points!
     * For S_4: H#H has (744/1032, 288/1032), L_1 has (744/5352, 4608/5352), L_2 has (744/74472, 73728/74472)!
     */
    ComplexDouble d5_hh[2] = { {1.0, 0.0}, {0.0, 0.0} };
    ComplexDouble d5_l1[2] = { {1.0, 0.0}, {0.0, 0.0} };

    ComplexDouble s4_l0[2] = { {sqrt(744.0 / 1032.0), 0.0},  {sqrt(288.0 / 1032.0), 0.0} };
    ComplexDouble s4_l1[2] = { {sqrt(744.0 / 5352.0), 0.0},  {sqrt(4608.0 / 5352.0), 0.0} };
    ComplexDouble s4_l2[2] = { {sqrt(744.0 / 74472.0), 0.0}, {sqrt(73728.0 / 74472.0), 0.0} };

    diffgeo_point_t* p_d5_0 = diffgeo_point_create(eng, d5_hh, 2);
    diffgeo_point_t* p_d5_1 = diffgeo_point_create(eng, d5_l1, 2);
    diffgeo_point_t* p_s4_0 = diffgeo_point_create(eng, s4_l0, 2);
    diffgeo_point_t* p_s4_1 = diffgeo_point_create(eng, s4_l1, 2);
    diffgeo_point_t* p_s4_2 = diffgeo_point_create(eng, s4_l2, 2);

    double dist_d5_01 = diffgeo_distance(eng, p_d5_0, p_d5_1);
    double dist_s4_01 = diffgeo_distance(eng, p_s4_0, p_s4_1);
    double dist_s4_12 = diffgeo_distance(eng, p_s4_1, p_s4_2);
    double dist_s4_02 = diffgeo_distance(eng, p_s4_0, p_s4_2);

    diffgeo_metric_tensor_t* g_s4_0 = diffgeo_compute_metric(eng, p_s4_0);
    double g00 = g_s4_0 ? g_s4_0->components[0].real : 0.0;

    /* Independent analytic Fubini-Study check: arccos(|<psi0|psi1>|) */
    double ov_01 = s4_l0[0].real * s4_l1[0].real + s4_l0[1].real * s4_l1[1].real;
    double fs_analytic_01 = acos(ov_01 > 1.0 ? 1.0 : ov_01);

    if (g_s4_0) diffgeo_metric_destroy(g_s4_0);
    diffgeo_point_destroy(p_d5_0);
    diffgeo_point_destroy(p_d5_1);
    diffgeo_point_destroy(p_s4_0);
    diffgeo_point_destroy(p_s4_1);
    diffgeo_point_destroy(p_s4_2);
    diffgeo_engine_destroy(eng);

    printf("{\n"
           "  \"engine\": \"qgtl-differential-geometry-classical-companion\",\n"
           "  \"classical_companion_only\": true,\n"
           "  \"outside_lean_trust_base\": true,\n"
           "  \"d5_fubini_study_dist_hh_to_l1\": %.12f,\n"
           "  \"s4_fubini_study_dist_l0_to_l1\": %.12f,\n"
           "  \"s4_fubini_study_dist_l1_to_l2\": %.12f,\n"
           "  \"s4_fubini_study_dist_l0_to_l2\": %.12f,\n"
           "  \"s4_analytic_fubini_study_l0_to_l1\": %.12f,\n"
           "  \"s4_metric_g00\": %.12f,\n"
           "  \"metric_separation_confirmed\": %s\n"
           "}\n",
           dist_d5_01, dist_s4_01, dist_s4_12, dist_s4_02, fs_analytic_01, g00,
           (dist_d5_01 < 1e-12 && dist_s4_01 > 0.3 && dist_s4_02 > dist_s4_01) ? "true" : "false");
    return 0;
}
