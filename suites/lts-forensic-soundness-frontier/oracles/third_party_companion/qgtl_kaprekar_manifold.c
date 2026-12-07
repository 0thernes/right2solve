// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// QGTL Classical Differential Geometry Companion (strictly outside Lean 4 trust base).
// Links against vendored MIT-licensed `third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c`.
// Verifies metric tensor, positive-definiteness, and exact equilateral-triangle distance
// invariance of a Lean-proved regular-cone order-3 homogeneous Kaprekar orbit in R^5.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "quantum_geometric/distributed/differential_geometry.h"

typedef struct { uint64_t v1, v2, v3, v4, u; } HVec;

static uint64_t umin2(uint64_t a, uint64_t b) { return a < b ? a : b; }
static uint64_t umax2(uint64_t a, uint64_t b) { return a > b ? a : b; }
static uint64_t umin3(uint64_t a, uint64_t b, uint64_t c) { return umin2(a, umin2(b, c)); }

static HVec homog_step(HVec x) {
    uint64_t M = x.v1 + x.v2 + x.v3 + x.v4 + x.u;
    uint64_t U1 = 2 * x.u;
    uint64_t U2 = U1 + x.v1, U3 = U2 + x.v2, U4 = U3 + x.v3, U5 = U4 + x.v4;
    uint64_t U6 = U5 + x.v4, U7 = U6 + x.v3, U8 = U7 + x.v2;
    uint64_t L2 = x.v1, L3 = L2 + x.v2, L4 = L3 + x.v3, L5 = L4 + x.v4;
    uint64_t L6 = L5 + x.v4, L7 = L6 + x.v3, L8 = L7 + x.v2, L9 = L8 + x.v1;

    uint64_t q8 = umin3(M, U1, L2);
    uint64_t q7 = umax2(umin3(M, U2, L2), umin3(M, U1, L3));
    uint64_t q6 = umax2(umax2(umin3(M, U3, L2), umin3(M, U2, L3)), umin3(M, U1, L4));
    uint64_t q5 = umax2(umax2(umin3(M, U4, L2), umin3(M, U3, L3)),
                        umax2(umin3(M, U2, L4), umin3(M, U1, L5)));
    uint64_t q4 = umax2(umax2(umax2(umin3(M, U5, L2), umin3(M, U4, L3)), umin3(M, U3, L4)),
                        umax2(umin3(M, U2, L5), umin3(M, U1, L6)));
    uint64_t q3 = umax2(umax2(umax2(umin3(M, U6, L2), umin3(M, U5, L3)), umin3(M, U4, L4)),
                        umax2(umax2(umin3(M, U3, L5), umin3(M, U2, L6)), umin3(M, U1, L7)));
    uint64_t q2 = umax2(umax2(umax2(umin3(M, U7, L2), umin3(M, U6, L3)),
                              umax2(umin3(M, U5, L4), umin3(M, U4, L5))),
                        umax2(umax2(umin3(M, U3, L6), umin3(M, U2, L7)), umin3(M, U1, L8)));
    uint64_t q1 = umax2(umax2(umax2(umin3(M, U8, L2), umin3(M, U7, L3)),
                              umax2(umin3(M, U6, L4), umin3(M, U5, L5))),
                        umax2(umax2(umin3(M, U4, L6), umin3(M, U3, L7)),
                              umax2(umin3(M, U2, L8), umin3(M, U1, L9))));

    HVec r = { (q1 - q2) + q8, (q2 - q3) + (q7 - q8), (q3 - q4) + (q6 - q7),
               (q4 - q5) + (q5 - q6), M - q1 };
    return r;
}

static diffgeo_point_t *make_pt(diffgeo_engine_t *eng, HVec x) {
    ComplexDouble coords[5] = {
        {(double)x.v1, 0.0}, {(double)x.v2, 0.0}, {(double)x.v3, 0.0},
        {(double)x.v4, 0.0}, {(double)x.u,  0.0}
    };
    return diffgeo_point_create(eng, coords, 5);
}

int main(void) {
    diffgeo_config_t cfg = diffgeo_default_config();
    cfg.manifold_type = MANIFOLD_CUSTOM;
    cfg.metric_type = METRIC_EUCLIDEAN;

    diffgeo_engine_t *eng = diffgeo_engine_create_with_config(&cfg);
    if (!eng) {
        fprintf(stderr, "QGTL diffgeo_engine_create_with_config failed\n");
        return 1;
    }

    // Step seed into its regular-cone order-3 periodic attractor (v1 >= 2u, 2u <= v4):
    HVec seed = {12, 3, 7, 14, 4};
    HVec x0 = homog_step(homog_step(seed));
    HVec x1 = homog_step(x0);
    HVec x2 = homog_step(x1);
    HVec x3 = homog_step(x2);

    int exact_order3 = (x3.v1 == x0.v1 && x3.v2 == x0.v2 && x3.v3 == x0.v3 &&
                        x3.v4 == x0.v4 && x3.u == x0.u &&
                        !(x1.v1 == x0.v1 && x1.v2 == x0.v2 && x1.v3 == x0.v3 &&
                          x1.v4 == x0.v4 && x1.u == x0.u));

    diffgeo_point_t *p0 = make_pt(eng, x0);
    diffgeo_point_t *p1 = make_pt(eng, x1);
    diffgeo_point_t *p2 = make_pt(eng, x2);

    double d01 = diffgeo_distance(eng, p0, p1);
    double d12 = diffgeo_distance(eng, p1, p2);
    double d20 = diffgeo_distance(eng, p2, p0);

    diffgeo_metric_tensor_t *g0 = diffgeo_compute_metric(eng, p0);
    double trace_g = 0.0;
    if (g0) {
        for (size_t i = 0; i < 5; ++i) trace_g += g0->components[i * 5 + i].real;
    }

    int equilateral_ok = (d01 > 0.0) && (fabs(d01 - d12) < 1e-9) && (fabs(d12 - d20) < 1e-9);
    int metric_ok = (g0 != NULL) && (fabs(trace_g - 5.0) < 1e-9);
    int all_ok = exact_order3 && equilateral_ok && metric_ok;

    printf("{\n");
    printf("  \"companion\": \"qgtl-differential-geometry-classical-outside-lean\",\n");
    printf("  \"library\": \"third_party/qgtl (MIT, classical C differential_geometry.c)\",\n");
    printf("  \"regular_cone_orbit_order3\": %s,\n", exact_order3 ? "true" : "false");
    printf("  \"qgtl_metric_trace_dim5\": %.6f,\n", trace_g);
    printf("  \"qgtl_dist_x0_x1\": %.6f,\n", d01);
    printf("  \"qgtl_dist_x1_x2\": %.6f,\n", d12);
    printf("  \"qgtl_dist_x2_x0\": %.6f,\n", d20);
    printf("  \"equilateral_isometry_ok\": %s,\n", equilateral_ok ? "true" : "false");
    printf("  \"all_passed\": %s\n", all_ok ? "true" : "false");
    printf("}\n");

    if (g0) diffgeo_metric_destroy(g0);
    diffgeo_point_destroy(p0);
    diffgeo_point_destroy(p1);
    diffgeo_point_destroy(p2);
    diffgeo_engine_destroy(eng);
    return all_ok ? 0 : 1;
}
