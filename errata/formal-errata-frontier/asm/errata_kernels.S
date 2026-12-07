/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Hand-written x86-64 GAS assembly kernels for lts-formal-errata-frontier:
 *   1. gcd_u64_asm(uint64_t a, uint64_t b) -> uint64_t
 *      Exact Euclidean GCD kernel for Manin P^1 coprime grid verification.
 *   2. orient2d_i64_asm(int64_t px, int64_t py, int64_t qx, int64_t qy,
 *                       int64_t rx, int64_t ry) -> int64_t
 *      Exact 64-bit signed cross product (qx-px)*(ry-py) - (qy-py)*(rx-px)
 *      for Holyhedron 2D punctured-face geometry verification.
 *
 * Supports both Windows x64 ABI (_WIN32) and System V AMD64 ABI (Linux/macOS).
 */

.intel_syntax noprefix
.text

.globl gcd_u64_asm
gcd_u64_asm:
#ifdef _WIN32
    /* Win64 ABI: rcx = a, rdx = b */
    mov rax, rcx
    mov r8, rdx
#else
    /* SysV AMD64 ABI: rdi = a, rsi = b */
    mov rax, rdi
    mov r8, rsi
#endif
.Lgcd_loop:
    test r8, r8
    jz .Lgcd_done
    xor rdx, rdx
    div r8           /* rax = quotient, rdx = rax % r8 */
    mov rax, r8
    mov r8, rdx
    jmp .Lgcd_loop
.Lgcd_done:
    ret

.globl orient2d_i64_asm
orient2d_i64_asm:
#ifdef _WIN32
    /* Win64 ABI: rcx=px, rdx=py, r8=qx, r9=qy, [rsp+40]=rx, [rsp+48]=ry */
    mov r10, QWORD PTR [rsp + 40]   /* rx */
    mov r11, QWORD PTR [rsp + 48]   /* ry */
    sub r8, rcx                     /* dx1 = qx - px */
    sub r9, rdx                     /* dy1 = qy - py */
    sub r10, rcx                    /* dx2 = rx - px */
    sub r11, rdx                    /* dy2 = ry - py */
    mov rax, r8
    imul rax, r11                   /* dx1 * dy2 */
    imul r9, r10                    /* dy1 * dx2 */
    sub rax, r9                     /* dx1*dy2 - dy1*dx2 */
    ret
#else
    /* SysV AMD64 ABI: rdi=px, rsi=py, rdx=qx, rcx=qy, r8=rx, r9=ry */
    sub rdx, rdi                    /* dx1 = qx - px */
    sub rcx, rsi                    /* dy1 = qy - py */
    sub r8, rdi                     /* dx2 = rx - px */
    sub r9, rsi                     /* dy2 = ry - py */
    mov rax, rdx
    imul rax, r9                    /* dx1 * dy2 */
    imul rcx, r8                    /* dy1 * dx2 */
    sub rax, rcx                    /* dx1*dy2 - dy1*dx2 */
    ret
#endif
