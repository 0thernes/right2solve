; SPDX-License-Identifier: Apache-2.0
; x86-64 NASM Assembly Modular Arithmetic Kernel (Microsoft x64 ABI)
; Exports:
;   uint64_t asm_modmul_u64(uint64_t a, uint64_t b, uint64_t m);
;   uint64_t asm_powmod_u64(uint64_t base, uint64_t exp, uint64_t m);
; Uses hardware 128-bit unsigned MUL/DIV with pre-reduction so division never overflows.
; Uses strictly volatile registers (rax, rcx, rdx, r8, r9, r10, r11): zero stack mutation.

bits 64
default rel

section .text
global asm_modmul_u64
global asm_powmod_u64

; rcx = a, rdx = b, r8 = m -> rax = (a * b) % m
asm_modmul_u64:
    mov r10, rdx            ; save b
    mov rax, rcx
    xor rdx, rdx
    div r8                  ; rdx = a % m
    mov r9, rdx
    mov rax, r10
    xor rdx, rdx
    div r8                  ; rdx = b % m
    mov rax, r9
    mul rdx                 ; rdx:rax = (a % m) * (b % m) < m^2 < m * 2^64
    div r8                  ; rdx = remainder
    mov rax, rdx
    ret

; rcx = base, rdx = exp, r8 = m -> rax = (base ^ exp) % m
asm_powmod_u64:
    mov r10, rdx            ; r10 = exp
    mov rax, rcx
    xor rdx, rdx
    div r8
    mov r9, rdx             ; r9 = base % m
    mov rax, 1
    xor rdx, rdx
    div r8
    mov r11, rdx            ; r11 = 1 % m (accumulator)
    test r10, r10
    jz .done
.loop:
    test r10, 1
    jz .square
    mov rax, r11
    mul r9
    div r8
    mov r11, rdx
.square:
    mov rax, r9
    mul r9
    div r8
    mov r9, rdx
    shr r10, 1
    jnz .loop
.done:
    mov rax, r11
    ret
