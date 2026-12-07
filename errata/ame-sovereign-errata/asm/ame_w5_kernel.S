/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Hand-written x86-64 Microsoft x64 ABI assembly verification kernels:
 *   1. int64_t w5_amp_asm(uint64_t x)
 *      Exact 6-qubit wheel graph state W_5 amplitude (+1 or -1) computed
 *      entirely in general-purpose registers (branchless, zero memory loads).
 *   2. int64_t routh_invariant_asm(int64_t p, int64_t q)
 *      Exact integer cycle Routh-Hurwitz invariant:
 *        -2 * p * (q - p) * (2 * (p - q)^2 + q^2)
 *      whose sign governs stability of M(C_n) at cos(2*pi*k/n) = p/q.
 */
.intel_syntax noprefix
.text

.globl w5_amp_asm
w5_amp_asm:
    /* Input: rcx = x (6-bit basis index in 0..63). Return: rax in {+1, -1}. */
    /* Rim edges (0,1), (1,2), (2,3), (3,4): mask = x & (x >> 1) & 0xF */
    mov     rax, rcx
    shr     rax, 1
    and     rax, rcx
    and     rax, 0x0F

    /* Fold 4-bit parity of rax into bit 0 */
    mov     rdx, rax
    shr     rdx, 2
    xor     rax, rdx
    mov     rdx, rax
    shr     rdx, 1
    xor     rax, rdx
    and     rax, 1

    /* Rim wrap edge (4,0): ((x >> 4) & x) & 1 */
    mov     r8, rcx
    shr     r8, 4
    and     r8, rcx
    and     r8, 1
    xor     rax, r8

    /* Hub edges (0..4, 5): if bit 5 of x is 1, XOR with parity of x & 0x1F */
    mov     r9, rcx
    shr     r9, 5
    and     r9, 1
    /* Compute 5-bit parity of (x & 0x1F) into r10 */
    mov     r10, rcx
    and     r10, 0x1F
    mov     r11, r10
    shr     r11, 4
    xor     r10, r11
    mov     r11, r10
    shr     r11, 2
    xor     r10, r11
    mov     r11, r10
    shr     r11, 1
    xor     r10, r11
    and     r10, 1
    and     r10, r9
    xor     rax, r10

    /* Map parity p in {0, 1} to amplitude 1 - 2*p in {+1, -1} */
    shl     rax, 1
    mov     rdx, 1
    sub     rdx, rax
    mov     rax, rdx
    ret

.globl routh_invariant_asm
routh_invariant_asm:
    /* Inputs: rcx = p, rdx = q. Return: rax = -2 * p * (q - p) * (2*(p - q)^2 + q^2). */
    mov     r8, rdx
    sub     r8, rcx             /* r8 = q - p */
    mov     r9, r8
    imul    r9, r9              /* r9 = (q - p)^2 = (p - q)^2 */
    shl     r9, 1               /* r9 = 2 * (p - q)^2 */
    mov     r10, rdx
    imul    r10, r10            /* r10 = q^2 */
    add     r9, r10             /* r9 = 2 * (p - q)^2 + q^2 */
    mov     rax, rcx            /* rax = p */
    neg     rax                 /* rax = -p */
    shl     rax, 1              /* rax = -2 * p */
    imul    rax, r8             /* rax = -2 * p * (q - p) */
    imul    rax, r9             /* rax = -2 * p * (q - p) * (2*(p - q)^2 + q^2) */
    ret
