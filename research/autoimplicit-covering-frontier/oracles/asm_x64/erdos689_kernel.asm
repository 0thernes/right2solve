; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Hand-written x86-64 NASM Assembly Verification Kernels (Windows x64 ABI)
;
; Exports:
;   uint64_t asm_fnv1a64_u64(uint64_t h, uint64_t v)
;   uint32_t asm_is_prime(uint64_t n)
;   uint32_t asm_sliding_max(const uint8_t *w_dbl, uint32_t M, uint32_t r)
;
; Windows x64 calling convention: args in rcx, rdx, r8, r9; return in rax.

bits 64
default rel

section .text
global asm_fnv1a64_u64
global asm_is_prime
global asm_sliding_max

; uint64_t asm_fnv1a64_u64(uint64_t h [rcx], uint64_t v [rdx])
asm_fnv1a64_u64:
    mov rax, rcx
    mov r8, 1099511628211          ; FNV-1a64 prime
    mov r9d, 8                     ; 8 bytes
.fnv_loop:
    movzx r10d, dl                 ; low byte of v
    xor rax, r10
    imul rax, r8
    shr rdx, 8
    dec r9d
    jnz .fnv_loop
    ret

; uint32_t asm_is_prime(uint64_t n [rcx])
asm_is_prime:
    cmp rcx, 2
    jb .not_prime
    je .is_prime
    test rcx, 1
    jz .not_prime
    mov r8, 3                      ; divisor d = 3
.prime_loop:
    mov rax, r8
    imul rax, r8                   ; d * d
    cmp rax, rcx
    ja .is_prime
    mov rax, rcx
    xor rdx, rdx
    div r8                         ; rdx = n % d
    test rdx, rdx
    jz .not_prime
    add r8, 2
    jmp .prime_loop
.is_prime:
    mov eax, 1
    ret
.not_prime:
    xor eax, eax
    ret

; uint32_t asm_sliding_max(const uint8_t *w_dbl [rcx], uint32_t M [edx], uint32_t r [r8d])
; Caller passes double-buffered w_dbl of length 2*M so w_dbl[u + r - 1] needs no modulo!
asm_sliding_max:
    test r8d, r8d
    jnz .non_zero_r
    xor eax, eax
    ret
.non_zero_r:
    xor eax, eax                   ; cur = 0
    xor r9d, r9d                   ; i = 0
.init_loop:
    movzx r10d, byte [rcx + r9]
    add eax, r10d
    inc r9d
    cmp r9d, r8d
    jb .init_loop
    mov r11d, eax                  ; best = cur
    mov r9d, 1                     ; u = 1
    cmp edx, 1
    jbe .done
.slide_loop:
    movzx r10d, byte [rcx + r9 - 1]
    sub eax, r10d                  ; cur -= w[u - 1]
    lea r10d, [r9d + r8d - 1]
    movzx r10d, byte [rcx + r10]
    add eax, r10d                  ; cur += w[u + r - 1]
    cmp eax, r11d
    cmova r11d, eax                ; best = max(best, cur)
    inc r9d
    cmp r9d, edx
    jb .slide_loop
.done:
    mov eax, r11d
    ret
