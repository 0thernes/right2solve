/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Hand-written x86-64 Microsoft x64 ABI Assembly Kernels for `lts-epistemic-collapse-frontier`.
 * Implements three exact integer / state-machine kernels with zero library calls:
 *   1. `asm_hypergeom_diff(int64_t N, int64_t i, int64_t j)`
 *      Computes `(i - j)*(2i - 2j + 2N + 1) - (j + 1)*(2j + 1 - 2N)` directly in 64-bit regs
 *      to cross-check `(i + 1)*(2i + 2N - 1 - 4j)` (Link 4, arXiv:2207.09757 lem-conv2).
 *   2. `asm_zsqrt2_norm_sq(int64_t a, int64_t b)`
 *      Computes the exact algebraic norm `a^2 - 2*b^2` in Z[sqrt(2)] (Link 3, Komlos/Kunisky).
 *   3. `asm_lexer_desync_check(const uint8_t *buf, uint64_t len)`
 *      Exact x86-64 DFA implementing the live 703e2bea `tools/lint.py` buggy scanner vs. patched
 *      char-literal-aware scanner, returning bitmask `(buggy_inStr << 0) | (buggy_inComment << 1)
 *      | (patched_inStr << 2) | (patched_inComment << 3)` (Link 5, ERR-07).
 *
 * Microsoft x64 ABI calling convention (Windows):
 *   Args: rcx (arg1), rdx (arg2), r8 (arg3), r9 (arg4)
 *   Return: rax
 *   Volatile regs: rax, rcx, rdx, r8, r9, r10, r11
 */

    .text
    .globl asm_hypergeom_diff
    .globl asm_zsqrt2_norm_sq
    .globl asm_lexer_desync_check

/* int64_t asm_hypergeom_diff(int64_t N [%rcx], int64_t i [%rdx], int64_t j [%r8]) */
asm_hypergeom_diff:
    /* r9 = i - j */
    movq    %rdx, %r9
    subq    %r8, %r9

    /* r10 = 2*(i - j) + 2*N + 1 */
    leaq    (%r9, %r9), %r10
    leaq    (%r10, %rcx, 2), %r10
    addq    $1, %r10

    /* rax = (i - j) * (2i - 2j + 2N + 1) */
    movq    %r9, %rax
    imulq   %r10, %rax

    /* r11 = j + 1 */
    leaq    1(%r8), %r11

    /* r9 = 2*j + 1 - 2*N */
    leaq    1(%r8, %r8), %r9
    subq    %rcx, %r9
    subq    %rcx, %r9

    /* r11 = (j + 1) * (2j + 1 - 2N) */
    imulq   %r9, %r11

    /* rax -= r11 */
    subq    %r11, %rax
    ret

/* int64_t asm_zsqrt2_norm_sq(int64_t a [%rcx], int64_t b [%rdx]) */
asm_zsqrt2_norm_sq:
    movq    %rcx, %rax
    imulq   %rcx, %rax          /* rax = a * a */
    movq    %rdx, %r8
    imulq   %rdx, %r8           /* r8 = b * b */
    addq    %r8, %r8            /* r8 = 2 * b * b */
    subq    %r8, %rax           /* rax = a^2 - 2*b^2 */
    ret

/* uint64_t asm_lexer_desync_check(const uint8_t *buf [%rcx], uint64_t len [%rdx])
 * Token bytes: 1=dquote, 2=squote, 3=bslash, 4=dash, 5=nl, 0=other
 * Returns: bit0=buggy.inStr, bit1=buggy.inComment, bit2=patched.inStr, bit3=patched.inComment
 */
asm_lexer_desync_check:
    pushq   %rbx
    pushq   %rsi
    pushq   %rdi
    /* Buggy state in r8b (bit0=inStr, bit1=inComment, bit2=escaped, bit3=prevDash) */
    xorl    %r8d, %r8d
    /* Patched state in r9b (bit0=inStr, bit1=inComment, bit2=escaped, bit3=prevDash, bit4=inChar) */
    xorl    %r9d, %r9d
    xorq    %r10, %r10          /* index = 0 */

.Lloop:
    cmpq    %rdx, %r10
    jae     .Ldone
    movzbq  (%rcx, %r10, 1), %rax   /* ch */

    /* ---- Update Buggy DFA (r8d) ---- */
    testl   $2, %r8d            /* inComment? */
    jz      .Lbug_not_com
    cmpq    $5, %rax            /* nl? */
    jne     .Lbug_done
    xorl    %r8d, %r8d
    jmp     .Lbug_done
.Lbug_not_com:
    testl   $1, %r8d            /* inStr? */
    jz      .Lbug_code
    testl   $4, %r8d            /* escaped? */
    jz      .Lbug_str_noesc
    movl    $1, %r8d
    jmp     .Lbug_done
.Lbug_str_noesc:
    cmpq    $3, %rax            /* bslash? */
    jne     .Lbug_str_chkq
    movl    $5, %r8d            /* inStr | escaped */
    jmp     .Lbug_done
.Lbug_str_chkq:
    cmpq    $1, %rax            /* dquote? */
    jne     .Lbug_done
    xorl    %r8d, %r8d
    jmp     .Lbug_done
.Lbug_code:
    cmpq    $1, %rax            /* dquote? */
    jne     .Lbug_code_dash
    movl    $1, %r8d            /* enter inStr */
    jmp     .Lbug_done
.Lbug_code_dash:
    cmpq    $4, %rax            /* dash? */
    jne     .Lbug_code_other
    testl   $8, %r8d            /* prevDash? */
    jz      .Lbug_set_dash
    movl    $2, %r8d            /* enter inComment */
    jmp     .Lbug_done
.Lbug_set_dash:
    movl    $8, %r8d
    jmp     .Lbug_done
.Lbug_code_other:
    xorl    %r8d, %r8d
.Lbug_done:

    /* ---- Update Patched DFA (r9d) ---- */
    testl   $2, %r9d            /* inComment? */
    jz      .Lpat_not_com
    cmpq    $5, %rax
    jne     .Lpat_done
    xorl    %r9d, %r9d
    jmp     .Lpat_done
.Lpat_not_com:
    testl   $1, %r9d            /* inStr? */
    jz      .Lpat_not_str
    testl   $4, %r9d
    jz      .Lpat_str_noesc
    movl    $1, %r9d
    jmp     .Lpat_done
.Lpat_str_noesc:
    cmpq    $3, %rax
    jne     .Lpat_str_chkq
    movl    $5, %r9d
    jmp     .Lpat_done
.Lpat_str_chkq:
    cmpq    $1, %rax
    jne     .Lpat_done
    xorl    %r9d, %r9d
    jmp     .Lpat_done
.Lpat_not_str:
    testl   $16, %r9d           /* inChar? */
    jz      .Lpat_code
    testl   $4, %r9d
    jz      .Lpat_chr_noesc
    movl    $16, %r9d
    jmp     .Lpat_done
.Lpat_chr_noesc:
    cmpq    $3, %rax
    jne     .Lpat_chr_chkq
    movl    $20, %r9d           /* inChar | escaped */
    jmp     .Lpat_done
.Lpat_chr_chkq:
    cmpq    $2, %rax            /* squote? */
    jne     .Lpat_done
    xorl    %r9d, %r9d
    jmp     .Lpat_done
.Lpat_code:
    cmpq    $1, %rax
    jne     .Lpat_code_sq
    movl    $1, %r9d
    jmp     .Lpat_done
.Lpat_code_sq:
    cmpq    $2, %rax
    jne     .Lpat_code_dash
    movl    $16, %r9d           /* enter inChar */
    jmp     .Lpat_done
.Lpat_code_dash:
    cmpq    $4, %rax
    jne     .Lpat_code_other
    testl   $8, %r9d
    jz      .Lpat_set_dash
    movl    $2, %r9d
    jmp     .Lpat_done
.Lpat_set_dash:
    movl    $8, %r9d
    jmp     .Lpat_done
.Lpat_code_other:
    xorl    %r9d, %r9d
.Lpat_done:

    incq    %r10
    jmp     .Lloop

.Ldone:
    movl    %r8d, %eax
    andl    $3, %eax
    movl    %r9d, %ebx
    andl    $3, %ebx
    shll    $2, %ebx
    orl     %ebx, %eax
    popq    %rdi
    popq    %rsi
    popq    %rbx
    ret
