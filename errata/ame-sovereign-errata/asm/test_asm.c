/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Differential test harness for hand-written x86-64 assembly kernels (`ame_w5_kernel.S`).
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern int64_t w5_amp_asm(uint64_t x);
extern int64_t routh_invariant_asm(int64_t p, int64_t q);

static int64_t w5_amp_ref(uint64_t x) {
    static const int edges[10][2] = {
        {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
        {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
    };
    int par = 0;
    for (int e = 0; e < 10; ++e) {
        par ^= (int)(((x >> edges[e][0]) & 1ULL) & ((x >> edges[e][1]) & 1ULL));
    }
    return par == 0 ? 1 : -1;
}

static int64_t routh_ref(int64_t p, int64_t q) {
    int64_t d = q - p;
    return -2 * p * d * (2 * d * d + q * q);
}

int main(void) {
    int amp_matches = 0;
    int64_t amp[64];
    for (uint64_t x = 0; x < 64; ++x) {
        int64_t a = w5_amp_asm(x);
        int64_t r = w5_amp_ref(x);
        amp[x] = a;
        if (a == r) amp_matches++;
    }

    int cuts_ok = 0;
    int gram_entries = 0;
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            for (int c = b + 1; c < 6; ++c) {
                int s[3] = {a, b, c};
                int sc[3];
                int k = 0;
                for (int q = 0; q < 6; ++q) {
                    if (q != a && q != b && q != c) sc[k++] = q;
                }
                bool perfect = true;
                for (int u = 0; u < 8; ++u) {
                    for (int w = 0; w < 8; ++w) {
                        int64_t g = 0;
                        for (int v = 0; v < 8; ++v) {
                            int xu = 0, xw = 0;
                            for (int bit = 0; bit < 3; ++bit) {
                                if ((u >> bit) & 1) xu |= (1 << s[bit]);
                                if ((w >> bit) & 1) xw |= (1 << s[bit]);
                                if ((v >> bit) & 1) {
                                    xu |= (1 << sc[bit]);
                                    xw |= (1 << sc[bit]);
                                }
                            }
                            g += amp[xu] * amp[xw];
                        }
                        gram_entries++;
                        if (g != (u == w ? 8 : 0)) perfect = false;
                    }
                }
                if (perfect) cuts_ok++;
            }
        }
    }

    int routh_checked = 0;
    int routh_matches = 0;
    for (int64_t q = 1; q <= 100; ++q) {
        for (int64_t p = -50; p < 50; ++p) {
            routh_checked++;
            if (routh_invariant_asm(p, q) == routh_ref(p, q)) routh_matches++;
        }
    }

    bool ok = (amp_matches == 64 && cuts_ok == 20 && gram_entries == 1280 &&
               routh_checked == 10000 && routh_matches == 10000);
    printf("{\"engine\":\"x86_64-asm\",\"amp_matches\":%d,\"cuts_ok\":%d,"
           "\"gram_entries\":%d,\"routh_matches\":%d,\"routh_checked\":%d,\"all_passed\":%s}\n",
           amp_matches, cuts_ok, gram_entries, routh_matches, routh_checked,
           ok ? "true" : "false");
    return ok ? 0 : 1;
}
