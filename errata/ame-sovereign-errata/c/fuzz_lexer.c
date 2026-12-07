/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Differential 100,000-case Lean 4 lexer DFA fuzzer (`naive_strip` vs `char_aware_strip`),
 * compiled with `-std=c11 -O2 -Wall -Wextra -Werror`.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Deterministic SplitMix64 PRNG for reproducible fuzzing */
static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Strip over ASCII-encoded Lean 4 token stream where '<' = '«' and '>' = '»' */
static size_t strip_dfa(const char *src, size_t len, char *out, bool char_aware) {
    size_t i = 0, o = 0;
    int block = 0;
    bool line = false, str = false, guil = false;

    while (i < len) {
        char c = src[i];
        char nxt = (i + 1 < len) ? src[i + 1] : '\0';
        if (line) {
            if (c == '\n') {
                line = false;
                out[o++] = '\n';
            }
            i++;
        } else if (block > 0) {
            if (c == '/' && nxt == '-') {
                block++;
                i += 2;
            } else if (c == '-' && nxt == '/') {
                block--;
                i += 2;
            } else {
                if (c == '\n') out[o++] = '\n';
                i++;
            }
        } else if (str) {
            if (c == '\\' && i + 1 < len) {
                i += 2;
            } else if (c == '"') {
                str = false;
                i++;
            } else {
                i++;
            }
        } else if (guil) {
            out[o++] = c;
            if (c == '>') guil = false;
            i++;
        } else if (c == '-' && nxt == '-') {
            line = true;
            i += 2;
        } else if (c == '/' && nxt == '-') {
            block = 1;
            i += 2;
        } else if (c == '"') {
            str = true;
            i++;
        } else if (char_aware && c == '\'') {
            bool prev_ident = (i > 0) &&
                              ((src[i - 1] >= 'a' && src[i - 1] <= 'z') ||
                               (src[i - 1] >= 'A' && src[i - 1] <= 'Z') ||
                               (src[i - 1] >= '0' && src[i - 1] <= '9') ||
                               src[i - 1] == '_' || src[i - 1] == '\'');
            if (!prev_ident) {
                if (i + 3 < len && src[i + 1] == '\\' && src[i + 3] == '\'') {
                    out[o++] = ' ';
                    i += 4;
                    continue;
                }
                if (i + 2 < len && src[i + 1] != '\'' && src[i + 1] != '\n' &&
                    src[i + 2] == '\'') {
                    out[o++] = ' ';
                    i += 3;
                    continue;
                }
            }
            out[o++] = c;
            i++;
        } else if (c == '<') {
            guil = true;
            out[o++] = c;
            i++;
        } else {
            out[o++] = c;
            i++;
        }
    }
    out[o] = '\0';
    return o;
}

#ifdef FUZZ_LIBFUZZER
/* libFuzzer target: build with `clang -DFUZZ_LIBFUZZER -fsanitize=fuzzer,address,undefined c/fuzz_lexer.c` */
#include <stdlib.h>
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    char *in = (char *)malloc(size + 1);
    char *out_n = (char *)malloc(size + 2);
    char *out_a = (char *)malloc(size + 2);
    if (in && out_n && out_a) {
        memcpy(in, data, size);
        in[size] = '\0';
        (void)strip_dfa(in, size, out_n, false);
        (void)strip_dfa(in, size, out_a, true);
    }
    free(in);
    free(out_n);
    free(out_a);
    return 0;
}
#else
int main(void) {
    static const char *const atoms[] = {
        " 'a' ", " '<' ", " '\"' ", " '\\'' ", " '\\\"' ", " -- > /-\n",
        " /- comment -/ ", " \"str\" ", " <ident> ", " x' ", " def ", "\n",
        " -- line\n", " /- /- nested -/ -/ ",
    };
    const size_t n_atoms = sizeof(atoms) / sizeof(atoms[0]);

    uint64_t seed = 0x20261206A357127ULL;
    const uint64_t CASES = 100000ULL;
    uint64_t naive_desyncs = 0;
    uint64_t aware_failures = 0;
    char buf[1024];
    char out_naive[1024];
    char out_aware[1024];

    for (uint64_t t = 0; t < CASES; ++t) {
        size_t pos = 0;
        uint64_t k = 2 + (splitmix64(&seed) % 8);
        for (uint64_t j = 0; j < k; ++j) {
            const char *a = atoms[splitmix64(&seed) % n_atoms];
            size_t al = strlen(a);
            if (pos + al + 32 < sizeof(buf)) {
                memcpy(buf + pos, a, al);
                pos += al;
            }
        }
        /* Always append a fresh top-level sentinel line outside comments */
        const char *tail = "\nSENTINEL_LIVE_CODE\n";
        size_t tl = strlen(tail);
        memcpy(buf + pos, tail, tl);
        pos += tl;
        buf[pos] = '\0';

        strip_dfa(buf, pos, out_naive, false);
        strip_dfa(buf, pos, out_aware, true);

        bool naive_has = strstr(out_naive, "SENTINEL_LIVE_CODE") != NULL;
        bool aware_has = strstr(out_aware, "SENTINEL_LIVE_CODE") != NULL;

        if (!aware_has) {
            aware_failures++;
        }
        if (aware_has && !naive_has) {
            naive_desyncs++;
        }
    }

    bool ok = (aware_failures == 0 && naive_desyncs > 10000);
    printf("{\"engine\":\"c11-lexer-fuzzer\",\"cases\":%llu,\"naive_desyncs\":%llu,"
           "\"char_aware_failures\":%llu,\"all_passed\":%s}\n",
           (unsigned long long)CASES, (unsigned long long)naive_desyncs,
           (unsigned long long)aware_failures, ok ? "true" : "false");
    return ok ? 0 : 1;
}
#endif
