; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Real x86-64 NASM Assembly kernels (Microsoft x64 ABI: rcx, rdx, r8, r9, [rsp+40], [rsp+48])

default rel
section .text

global ef_thresh_eq_asm
global ef_color_code_asm
global ef_orient_i128_asm

; uint64_t ef_thresh_eq_asm(uint64_t T=rcx, uint64_t a=rdx, uint64_t b=r8)
; Branchless min(a, T) == min(b, T) -> {0, 1}
ef_thresh_eq_asm:
    cmp     rdx, rcx
    cmova   rdx, rcx
    cmp     r8, rcx
    cmova   r8, rcx
    xor     eax, eax
    cmp     rdx, r8
    sete    al
    ret

; uint64_t ef_color_code_asm(uint64_t c=rcx, const uint64_t *masks=rdx, uint64_t v=r8)
; Packs bit v of masks[0..c-1] into LSB-first color code using x86-64 bt/bts
ef_color_code_asm:
    xor     eax, eax        ; result = 0
    xor     r9d, r9d        ; i = 0
.loop:
    cmp     r9, rcx
    jae     .done
    mov     r10, [rdx + r9*8]
    bt      r10, r8         ; CF = bit v of masks[i]
    jnc     .next
    bts     rax, r9         ; set bit i of result
.next:
    inc     r9
    jmp     .loop
.done:
    ret

; int64_t ef_orient_i128_asm(int64_t ax=rcx, int64_t ay=rdx, int64_t bx=r8, int64_t by=r9,
;                            int64_t cx=[rsp+40], int64_t cy=[rsp+48])
; Exact 128-bit signed cross product sign((bx-ax)*(cy-ay) - (by-ay)*(cx-ax)) in {-1, 0, +1}
ef_orient_i128_asm:
    push    rbx
    ; Stack shifted by 8 bytes: cx = [rsp+48], cy = [rsp+56]
    mov     r10, [rsp + 48] ; cx
    mov     r11, [rsp + 56] ; cy
    sub     r8, rcx         ; dx1 = bx - ax
    sub     r9, rdx         ; dy1 = by - ay
    sub     r10, rcx        ; dx2 = cx - ax
    sub     r11, rdx        ; dy2 = cy - ay

    ; p1 = dx1 * dy2 -> rdx:rax (signed 128-bit)
    mov     rax, r8
    imul    r11             ; rdx:rax = dx1 * dy2
    mov     rcx, rax        ; p1_lo
    mov     rbx, rdx        ; p1_hi

    ; p2 = dy1 * dx2 -> rdx:rax (signed 128-bit)
    mov     rax, r9
    imul    r10             ; rdx:rax = dy1 * dx2

    ; diff = p1 - p2 -> rbx:rcx
    sub     rcx, rax
    sbb     rbx, rdx

    ; Check sign of 128-bit signed integer (rbx:rcx)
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
