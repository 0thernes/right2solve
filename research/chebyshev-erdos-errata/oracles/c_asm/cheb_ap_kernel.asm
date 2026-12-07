; Hand-written x86-64 NASM Assembly (Microsoft x64 Win64 ABI)
; Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
; License: Apache-2.0
;
; Exports:
;   uint64_t cheb_c_mod_asm(uint64_t p, uint64_t m, uint64_t x);
;     Computes C_m(x) mod p where C_0(x)=2, C_1(x)=x, C_{k+2}(x) = x*C_{k+1}(x) - C_k(x) (mod p).
;   uint64_t has_ap3_mask_asm(uint64_t n, uint64_t mask);
;     Returns 1 iff bitmask `mask` on {0, ..., n-1} contains a nontrivial 3-term AP, else 0.
;
; Win64 ABI:
;   Args: rcx, rdx, r8, r9
;   Return: rax
;   Volatile: rax, rcx, rdx, r8, r9, r10, r11
;   Non-volatile (callee-saved): rbx, rbp, rdi, rsi, r12, r13, r14, r15

default rel
section .text
global cheb_c_mod_asm
global has_ap3_mask_asm

; uint64_t cheb_c_mod_asm(uint64_t p [rcx], uint64_t m [rdx], uint64_t x [r8])
cheb_c_mod_asm:
    push rbx
    push r12
    push r13
    push r14

    mov r12, rcx        ; r12 = p
    mov r13, rdx        ; r13 = m
    mov r14, r8         ; r14 = x

    test r12, r12
    jz .ret_zero

    ; a = 2 % p
    mov rax, 2
    xor rdx, rdx
    div r12
    mov rbx, rdx        ; rbx = a = 2 % p

    ; if m == 0, return a
    test r13, r13
    jz .ret_a

    ; b = x % p
    mov rax, r14
    xor rdx, rdx
    div r12
    mov r9, rdx         ; r9 = b = x % p
    mov r14, rdx        ; r14 = x % p (reduced x)

    ; loop counter = m - 1
    dec r13
    jz .ret_b

.cheb_loop:
    ; next = (x_red * b + p - a) % p
    mov rax, r14
    mul r9              ; rdx:rax = x_red * b
    add rax, r12
    adc rdx, 0
    sub rax, rbx
    sbb rdx, 0
    div r12             ; rdx = next = (x_red * b + p - a) % p
    mov rbx, r9         ; a = b
    mov r9, rdx         ; b = next
    dec r13
    jnz .cheb_loop

.ret_b:
    mov rax, r9
    jmp .done

.ret_a:
    mov rax, rbx
    jmp .done

.ret_zero:
    xor eax, eax

.done:
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; uint64_t has_ap3_mask_asm(uint64_t n [rcx], uint64_t mask [rdx])
; Checks if there exist a >= 0, d >= 1 with a + 2*d < n and bits a, a+d, a+2*d all set in mask.
has_ap3_mask_asm:
    push rbx
    push r12
    push r13

    mov r12, rcx        ; r12 = n
    mov r13, rdx        ; r13 = mask
    xor r8, r8          ; a = 0

.loop_a:
    cmp r8, r12
    jae .no_ap

    ; test bit a in mask
    bt r13, r8
    jnc .next_a

    mov r9, 1           ; d = 1
.loop_d:
    ; end = a + 2*d
    lea r10, [r8 + r9*2]
    cmp r10, r12
    jae .next_a

    ; mid = a + d
    lea r11, [r8 + r9]
    bt r13, r11
    jnc .next_d
    bt r13, r10
    jc .found_ap

.next_d:
    inc r9
    jmp .loop_d

.next_a:
    inc r8
    jmp .loop_a

.found_ap:
    mov eax, 1
    jmp .ap_done

.no_ap:
    xor eax, eax

.ap_done:
    pop r13
    pop r12
    pop rbx
    ret
