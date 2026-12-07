/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Hand-written x86-64 GNU Assembly kernel for Lean 4 UTF-8 lexical trigger detection.
 * Supports BOTH Microsoft x64 ABI (_WIN64: rcx, rdx, r8) and System V AMD64 ABI
 * (Linux/macOS: rdi, rsi, rdx) via preprocessor guard so CI on Ubuntu AND local Windows
 * assemble the exact same x86-64 instruction stream!
 *
 * C prototype:
 *   typedef struct {
 *       uint64_t single_quotes;
 *       uint64_t double_quotes;
 *       uint64_t guillemet_open;     // UTF-8: 0xC2 0xAB ('«')
 *       uint64_t guillemet_close;    // UTF-8: 0xC2 0xBB ('»')
 *       uint64_t block_open;         // "/-"
 *       uint64_t block_close;        // "-/"
 *       uint64_t line_comment;       // "--"
 *       uint64_t char_guillemet_hit; // "'«'" (0x27 0xC2 0xAB 0x27) -> ERR-01 desync trigger
 *   } FesAsmScanStats;
 *
 *   uint64_t fes_asm_scan_lean_triggers(const uint8_t *buf, size_t len, FesAsmScanStats *out);
 *   Returns total trigger count (sum of all 8 counters).
 */

.intel_syntax noprefix
.text
.globl fes_asm_scan_lean_triggers

fes_asm_scan_lean_triggers:
    /* Normalize calling convention to:
     *   r9  = buf (const uint8_t *)
     *   r10 = len (size_t)
     *   r11 = out (FesAsmScanStats *)
     * Only volatile/caller-saved registers (rax, rcx, rdx, r8, r9, r10, r11) are touched;
     * push rbx, rsi, rdi only if needed — here we use pure caller-saved + save rbx!
     */
    push    rbx
#ifdef _WIN32
    mov     r9, rcx
    mov     r10, rdx
    mov     r11, r8
#else
    mov     r9, rdi
    mov     r10, rsi
    mov     r11, rdx
#endif

    /* Zero out the 8 uint64_t fields of *out (64 bytes) */
    xor     eax, eax
    mov     QWORD PTR [r11 + 0],  rax
    mov     QWORD PTR [r11 + 8],  rax
    mov     QWORD PTR [r11 + 16], rax
    mov     QWORD PTR [r11 + 24], rax
    mov     QWORD PTR [r11 + 32], rax
    mov     QWORD PTR [r11 + 40], rax
    mov     QWORD PTR [r11 + 48], rax
    mov     QWORD PTR [r11 + 56], rax

    xor     ecx, ecx                /* i = 0 */

.Lloop:
    cmp     rcx, r10
    jae     .Ldone

    movzx   eax, BYTE PTR [r9 + rcx]

    /* Check single quote 0x27 (and 4-byte ERR-01 trigger 0x27 0xC2 0xAB 0x27) */
    cmp     al, 0x27
    jne     .Lchk_dquote
    inc     QWORD PTR [r11 + 0]
    lea     rdx, [rcx + 3]
    cmp     rdx, r10
    jae     .Lnext
    cmp     BYTE PTR [r9 + rcx + 1], 0xC2
    jne     .Lnext
    cmp     BYTE PTR [r9 + rcx + 2], 0xAB
    jne     .Lnext
    cmp     BYTE PTR [r9 + rcx + 3], 0x27
    jne     .Lnext
    inc     QWORD PTR [r11 + 56]
    jmp     .Lnext

.Lchk_dquote:
    cmp     al, 0x22
    jne     .Lchk_utf8_c2
    inc     QWORD PTR [r11 + 8]
    jmp     .Lnext

.Lchk_utf8_c2:
    cmp     al, 0xC2
    jne     .Lchk_slash
    lea     rdx, [rcx + 1]
    cmp     rdx, r10
    jae     .Lnext
    movzx   ebx, BYTE PTR [r9 + rcx + 1]
    cmp     bl, 0xAB                /* '«' */
    jne     .Lchk_guil_close
    inc     QWORD PTR [r11 + 16]
    jmp     .Lnext
.Lchk_guil_close:
    cmp     bl, 0xBB                /* '»' */
    jne     .Lnext
    inc     QWORD PTR [r11 + 24]
    jmp     .Lnext

.Lchk_slash:
    cmp     al, 0x2F                /* '/' */
    jne     .Lchk_dash
    lea     rdx, [rcx + 1]
    cmp     rdx, r10
    jae     .Lnext
    cmp     BYTE PTR [r9 + rcx + 1], 0x2D  /* '-' -> "/-" */
    jne     .Lnext
    inc     QWORD PTR [r11 + 32]
    jmp     .Lnext

.Lchk_dash:
    cmp     al, 0x2D                /* '-' */
    jne     .Lnext
    lea     rdx, [rcx + 1]
    cmp     rdx, r10
    jae     .Lnext
    movzx   ebx, BYTE PTR [r9 + rcx + 1]
    cmp     bl, 0x2F                /* '/' -> "-/" */
    jne     .Lchk_line_cmt
    inc     QWORD PTR [r11 + 40]
    jmp     .Lnext
.Lchk_line_cmt:
    cmp     bl, 0x2D                /* '-' -> "--" */
    jne     .Lnext
    inc     QWORD PTR [r11 + 48]

.Lnext:
    inc     rcx
    jmp     .Lloop

.Ldone:
    /* Return total sum of all 8 counters in rax */
    mov     rax, QWORD PTR [r11 + 0]
    add     rax, QWORD PTR [r11 + 8]
    add     rax, QWORD PTR [r11 + 16]
    add     rax, QWORD PTR [r11 + 24]
    add     rax, QWORD PTR [r11 + 32]
    add     rax, QWORD PTR [r11 + 40]
    add     rax, QWORD PTR [r11 + 48]
    add     rax, QWORD PTR [r11 + 56]
    pop     rbx
    ret

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
