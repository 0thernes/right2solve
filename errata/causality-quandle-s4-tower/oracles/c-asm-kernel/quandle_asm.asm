; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
; Hand-written Win64 x86-64 NASM assembly kernels for dihedral conjugation quandle & H#H counting.
; Windows x64 ABI: args in rcx, rdx, r8, r9; return in rax; callee-saved: rbx, rbp, rdi, rsi, r12-r15.

default rel
section .text

global dih_hh_formula_asm
global dih_commutes_asm
global dih_hh_bruteforce_asm
global s4_tower_term_asm

; uint64_t dih_hh_formula_asm(uint64_t n)
; Exact closed form: odd n => n^3 + 3n^2 + 4n; even n => n^3 + 6n^2 + 16n
dih_hh_formula_asm:
    mov rax, rcx        ; n
    imul rax, rcx       ; n^2
    mov rdx, rax        ; rdx = n^2
    imul rax, rcx       ; rax = n^3
    test rcx, 1
    jz .even
    ; odd: n^3 + 3*n^2 + 4*n
    lea r8, [rdx + rdx*2]   ; 3*n^2
    add rax, r8
    lea r9, [rcx*4]         ; 4*n
    add rax, r9
    ret
.even:
    ; even: n^3 + 6*n^2 + 16*n
    lea r8, [rdx + rdx*2]   ; 3*n^2
    add r8, r8              ; 6*n^2
    add rax, r8
    shl rcx, 4              ; 16*n
    add rax, rcx
    ret

; uint64_t dih_commutes_asm(uint64_t n, uint64_t r1_f1, uint64_t r2_f2)
; Encodes (r, f) as r + (f ? n : 0). Returns 1 iff x1 * x2 == x2 * x1 in D_n, else 0.
; In D_n:
;   ab.r = (!f1) ? (r1 + r2) % n : (r1 + n - r2) % n
;   ba.r = (!f2) ? (r2 + r1) % n : (r2 + n - r1) % n
;   ab.f = f1 ^ f2 == ba.f always! So x1*x2 == x2*x1 iff ab.r == ba.r!
dih_commutes_asm:
    ; rcx = n, rdx = idx1, r8 = idx2
    xor r10d, r10d      ; f1 = 0
    mov rax, rdx
    cmp rax, rcx
    jb .got_f1
    sub rax, rcx
    mov r10d, 1         ; f1 = 1
.got_f1:
    ; rax = r1, r10 = f1
    xor r11d, r11d      ; f2 = 0
    mov r9, r8
    cmp r9, rcx
    jb .got_f2
    sub r9, rcx
    mov r11d, 1         ; f2 = 1
.got_f2:
    ; r9 = r2, r11 = f2
    ; Compute ab.r into rdx:
    test r10d, r10d
    jnz .f1_refl
    mov rdx, rax
    add rdx, r9
    cmp rdx, rcx
    jb .got_ab
    sub rdx, rcx
    jmp .got_ab
.f1_refl:
    mov rdx, rax
    add rdx, rcx
    sub rdx, r9
    cmp rdx, rcx
    jb .got_ab
    sub rdx, rcx
.got_ab:
    ; Compute ba.r into r8:
    test r11d, r11d
    jnz .f2_refl
    mov r8, r9
    add r8, rax
    cmp r8, rcx
    jb .got_ba
    sub r8, rcx
    jmp .got_ba
.f2_refl:
    mov r8, r9
    add r8, rcx
    sub r8, rax
    cmp r8, rcx
    jb .got_ba
    sub r8, rcx
.got_ba:
    xor eax, eax
    cmp rdx, r8
    sete al
    ret

; uint64_t dih_hh_bruteforce_asm(uint64_t n)
; Brute-force sum_{x3 in D_n} (|C_{D_n}(x3)|)^2 directly in x86-64 assembly!
dih_hh_bruteforce_asm:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    mov r12, rcx        ; n
    lea r13, [rcx*2]    ; order = 2*n
    xor r14, r14        ; total = 0
    xor rbx, rbx        ; x3 = 0
.loop_x3:
    cmp rbx, r13
    jae .done
    xor rsi, rsi        ; deg = 0
    xor rdi, rdi        ; x1 = 0
.loop_x1:
    cmp rdi, r13
    jae .end_x1
    mov rcx, r12
    mov rdx, rdi
    mov r8, rbx
    call dih_commutes_asm
    add rsi, rax
    inc rdi
    jmp .loop_x1
.end_x1:
    mov rax, rsi
    imul rax, rsi       ; deg^2
    add r14, rax
    inc rbx
    jmp .loop_x3
.done:
    mov rax, r14
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; uint64_t s4_tower_term_asm(uint64_t m)
; Exact S_4 tower: 744 + 288 * 16^m (valid for m <= 13 in uint64_t)
s4_tower_term_asm:
    mov rax, 1
    shl rcx, 2          ; 4*m
    shl rax, cl         ; 16^m = 2^(4m)
    imul rax, 288
    add rax, 744
    ret
