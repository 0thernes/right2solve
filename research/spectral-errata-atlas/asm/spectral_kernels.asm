; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; Hand-written x86-64 NASM Assembly Verification Kernels (Microsoft x64 / Win64 ABI)
; Assemble: nasm -f win64 asm/spectral_kernels.asm -o asm/spectral_kernels.obj
;
; Exported symbols (Win64 ABI: args in RCX, RDX, R8, R9; return in RAX):
;   1. asm_zhang_hurwitz_boundary(int64_t R, int64_t u, int64_t y) -> int64_t
;        Computes exact H_Zhang(R, u, y) = (3*u^2 + R^2)*y^2 - u^2*(R + u)^2.
;   2. asm_gf2_sym_rank(uint64_t m, uint64_t upper_mask) -> uint64_t
;        Exact Gaussian elimination rank over GF(2) for symmetric m x m matrices (1 <= m <= 5)
;        encoded by their m*(m+1)/2 upper-triangular bits in upper_mask.
;   3. asm_fnv1a_step(uint64_t h, uint64_t val) -> uint64_t
;        Feeds 8 little-endian bytes of val into a 64-bit FNV-1a digest.

default rel
section .text

global asm_zhang_hurwitz_boundary
global asm_gf2_sym_rank
global asm_fnv1a_step

; ---------------------------------------------------------------------------
; int64_t asm_zhang_hurwitz_boundary(int64_t R [rcx], int64_t u [rdx], int64_t y [r8])
;   Returns (3*u^2 + R^2)*y^2 - u^2*(R + u)^2
; ---------------------------------------------------------------------------
asm_zhang_hurwitz_boundary:
    mov     r9, rdx
    imul    r9, rdx             ; r9  = u^2
    mov     r10, rcx
    imul    r10, rcx            ; r10 = R^2
    lea     r11, [r9 + r9*2]    ; r11 = 3*u^2
    add     r11, r10            ; r11 = 3*u^2 + R^2
    mov     rax, r8
    imul    rax, r8             ; rax = y^2
    imul    rax, r11            ; rax = (3*u^2 + R^2)*y^2
    lea     r10, [rcx + rdx]    ; r10 = R + u
    imul    r10, r10            ; r10 = (R + u)^2
    imul    r10, r9             ; r10 = u^2*(R + u)^2
    sub     rax, r10            ; rax = H_Zhang(R, u, y)
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_gf2_sym_rank(uint64_t m [rcx], uint64_t upper_mask [rdx])
;   Decodes upper-triangular bitmask into rows[0..m-1] on stack (1 <= m <= 5),
;   performs exact GF(2) Gaussian elimination, returns rank in RAX.
;   Uses volatile registers + saves RBX, RSI, RDI, R12, R13 per Win64 ABI.
; ---------------------------------------------------------------------------
asm_gf2_sym_rank:
    push    rbx
    push    rsi
    push    rdi
    push    r12
    push    r13
    sub     rsp, 48             ; local rows[8] (8 x uint8_t at [rsp..rsp+7])

    ; Zero rows[0..7]
    xor     eax, eax
    mov     qword [rsp], rax

    ; Decode upper triangle: idx = 0; for i=0..m-1: for j=i..m-1: if (mask >> idx) & 1, set bit j in row[i] and bit i in row[j]
    xor     r8d, r8d            ; i = 0
    xor     r9d, r9d            ; bit_idx = 0
.dec_i:
    cmp     r8, rcx
    jge     .dec_done
    mov     r10, r8             ; j = i
.dec_j:
    cmp     r10, rcx
    jge     .dec_next_i
    bt      rdx, r9
    jnc     .dec_skip
    ; set bit j in row[i]
    mov     eax, 1
    mov     r11, rcx            ; save m? no, use cl carefully
    mov     r12, rcx            ; save m in r12
    mov     cl, r10b
    shl     eax, cl
    or      byte [rsp + r8], al
    ; set bit i in row[j]
    mov     eax, 1
    mov     cl, r8b
    shl     eax, cl
    or      byte [rsp + r10], al
    mov     rcx, r12            ; restore m
.dec_skip:
    inc     r9
    inc     r10
    jmp     .dec_j
.dec_next_i:
    inc     r8
    jmp     .dec_i

.dec_done:
    ; Exact GF(2) row reduction: rank = 0; for col = 0..m-1
    xor     eax, eax            ; rank = 0
    xor     r8d, r8d            ; col = 0
.elim_col:
    cmp     r8, rcx
    jge     .elim_done
    ; compute col_mask = 1 << col in r9b
    mov     r12, rcx
    mov     r9d, 1
    mov     cl, r8b
    shl     r9d, cl
    mov     rcx, r12

    ; find pivot row p in [rank..m-1] with (rows[p] & col_mask) != 0
    mov     r10, rax            ; p = rank
.find_piv:
    cmp     r10, rcx
    jge     .next_col
    movzx   r11d, byte [rsp + r10]
    test    r11d, r9d
    jnz     .got_piv
    inc     r10
    jmp     .find_piv

.got_piv:
    ; swap rows[rank] and rows[p]
    movzx   esi, byte [rsp + rax]
    mov     byte [rsp + rax], r11b
    mov     byte [rsp + r10], sil
    ; pivot row value is in r11b; eliminate from all rows r > rank
    mov     rdi, rax
    inc     rdi
.xor_rows:
    cmp     rdi, rcx
    jge     .inc_rank
    movzx   esi, byte [rsp + rdi]
    test    esi, r9d
    jz      .xor_next
    xor     esi, r11d
    mov     byte [rsp + rdi], sil
.xor_next:
    inc     rdi
    jmp     .xor_rows

.inc_rank:
    inc     rax
.next_col:
    inc     r8
    jmp     .elim_col

.elim_done:
    add     rsp, 48
    pop     r13
    pop     r12
    pop     rdi
    pop     rsi
    pop     rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_fnv1a_step(uint64_t h [rcx], uint64_t val [rdx])
;   Feeds all 8 little-endian bytes of val into FNV-1a 64-bit hash h.
; ---------------------------------------------------------------------------
asm_fnv1a_step:
    mov     rax, rcx
    mov     r8, 0x00000100000001b3
    mov     r9d, 8
.fnv_loop:
    movzx   r10d, dl
    xor     rax, r10
    imul    rax, r8
    shr     rdx, 8
    dec     r9d
    jnz     .fnv_loop
    ret
