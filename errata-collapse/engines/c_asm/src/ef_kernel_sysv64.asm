; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Real x86-64 NASM Assembly kernels (System V AMD64 ELF ABI: rdi, rsi, rdx, rcx, r8, r9)

default rel
section .text

global ef_thresh_eq_asm
global ef_color_code_asm
global ef_orient_i128_asm

; uint64_t ef_thresh_eq_asm(uint64_t T=rdi, uint64_t a=rsi, uint64_t b=rdx)
ef_thresh_eq_asm:
    cmp     rsi, rdi
    cmova   rsi, rdi
    cmp     rdx, rdi
    cmova   rdx, rdi
    xor     eax, eax
    cmp     rsi, rdx
    sete    al
    ret

; uint64_t ef_color_code_asm(uint64_t c=rdi, const uint64_t *masks=rsi, uint64_t v=rdx)
ef_color_code_asm:
    xor     eax, eax
    xor     r9d, r9d
.loop:
    cmp     r9, rdi
    jae     .done
    mov     r10, [rsi + r9*8]
    bt      r10, rdx
    jnc     .next
    bts     rax, r9
.next:
    inc     r9
    jmp     .loop
.done:
    ret

; int64_t ef_orient_i128_asm(int64_t ax=rdi, int64_t ay=rsi, int64_t bx=rdx, int64_t by=rcx,
;                            int64_t cx=r8, int64_t cy=r9)
ef_orient_i128_asm:
    push    rbx
    mov     r10, rdx
    sub     r10, rdi        ; dx1 = bx - ax
    mov     r11, rcx
    sub     r11, rsi        ; dy1 = by - ay
    sub     r8, rdi         ; dx2 = cx - ax
    sub     r9, rsi         ; dy2 = cy - ay

    mov     rax, r10
    imul    r9              ; rdx:rax = dx1 * dy2
    mov     rcx, rax
    mov     rbx, rdx

    mov     rax, r11
    imul    r8              ; rdx:rax = dy1 * dx2

    sub     rcx, rax
    sbb     rbx, rdx

    test    rbx, rbx
    js      .neg
    jnz     .pos
    test    rcx, rcx
    jnz     .pos
    xor     eax, eax
    pop     rbx
    ret
.pos:
    mov     eax, 1
    pop     rbx
    ret
.neg:
    mov     rax, -1
    pop     rbx
    ret

section .note.GNU-stack noalloc noexec nowrite progbits
