; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; Hand-written x86-64 NASM Assembly (Microsoft x64 ABI) computing the exact
; decimal Kaprekar prefix sums L[0..10], U[0..10] and closed-form max-min
; cumulative difference vector:
;   out_C[0] = m = floor(width / 2)
;   out_C[d] = max_{0 <= y <= 9-d} min(m, U[10 - d - y], L[y + 1])  for d = 1..9
;
; Prototype:
;   void kap_eval_C_asm(const uint32_t h[10], uint32_t out_C[10]);
;     rcx = h (const uint32_t[10])
;     rdx = out_C (uint32_t[10])

default rel
section .text
global kap_eval_C_asm

kap_eval_C_asm:
    push rbx
    push rbp
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15
    sub rsp, 96                 ; [rsp+0..43] = L[0..10], [rsp+48..91] = U[0..10]

    ; Compute L[0..10] and U[0..10]
    xor eax, eax
    mov dword [rsp], 0          ; L[0] = 0
    mov dword [rsp + 48], 0     ; U[0] = 0
    xor r8d, r8d                ; accL = 0
    xor r9d, r9d                ; accU = 0
    mov r10d, 1                 ; k = 1..10
.prefix_loop:
    ; L[k] = L[k-1] + h[k-1]
    mov eax, dword [rcx + r10*4 - 4]
    add r8d, eax
    mov dword [rsp + r10*4], r8d

    ; U[k] = U[k-1] + h[10-k]
    mov r11, 10
    sub r11, r10
    mov eax, dword [rcx + r11*4]
    add r9d, eax
    mov dword [rsp + 48 + r10*4], r9d

    inc r10
    cmp r10, 11
    jl .prefix_loop

    ; m = width / 2 = L[10] >> 1
    mov r8d, dword [rsp + 40]   ; width = L[10]
    shr r8d, 1                  ; r8d = m
    mov dword [rdx], r8d        ; out_C[0] = m

    ; Outer loop: d = 1..9 in r9
    mov r9, 1
.d_loop:
    xor eax, eax                ; best = 0
    mov r10, 9
    sub r10, r9                 ; max_y = 9 - d
    xor r11, r11                ; y = 0
.y_loop:
    ; uj = 10 - d - y
    mov rbx, 10
    sub rbx, r9
    sub rbx, r11
    mov esi, dword [rsp + 48 + rbx*4]   ; U[uj]
    mov edi, dword [rsp + r11*4 + 4]    ; L[y + 1]

    ; esi = min(U[uj], L[y+1])
    cmp esi, edi
    cmova esi, edi
    ; esi = min(m, esi)
    cmp esi, r8d
    cmova esi, r8d
    ; best = max(best, esi)
    cmp eax, esi
    cmovb eax, esi

    inc r11
    cmp r11, r10
    jle .y_loop

    mov dword [rdx + r9*4], eax ; out_C[d] = best
    inc r9
    cmp r9, 10
    jl .d_loop

    add rsp, 96
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbp
    pop rbx
    ret
