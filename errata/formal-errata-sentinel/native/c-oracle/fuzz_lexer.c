/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * libFuzzer harness (LLVMFuzzerTestOneInput) for the hand-written x86-64 ASM
 * Lean 4 UTF-8 trigger scanner (`native/asm-kernel/lexer_scan.S`).
 *
 * Build on Linux with Clang:
 *   clang -O1 -g -fsanitize=fuzzer,address,undefined \
 *     native/c-oracle/fuzz_lexer.c native/asm-kernel/lexer_scan.S -o fuzz_lexer
 */

#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint64_t single_quotes;
    uint64_t double_quotes;
    uint64_t guillemet_open;
    uint64_t guillemet_close;
    uint64_t block_open;
    uint64_t block_close;
    uint64_t line_comment;
    uint64_t char_guillemet_hit;
} FesAsmScanStats;

extern uint64_t fes_asm_scan_lean_triggers(
    const uint8_t *buf, size_t len, FesAsmScanStats *out);

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    FesAsmScanStats st;
    uint64_t total = fes_asm_scan_lean_triggers(data, size, &st);
    uint64_t sum = st.single_quotes + st.double_quotes + st.guillemet_open +
                   st.guillemet_close + st.block_open + st.block_close +
                   st.line_comment + st.char_guillemet_hit;
    if (total != sum) {
        __builtin_trap();
    }
    return 0;
}
