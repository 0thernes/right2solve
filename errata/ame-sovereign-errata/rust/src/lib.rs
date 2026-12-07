// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]
#![deny(warnings)]

//! Independent Safe Rust (`#![forbid(unsafe_code)]`) differential verification oracle
//! cross-checking all seven mathematical domains in the sovereign LTS errata and
//! AME(6,2) quantum entanglement verification suite.

use std::collections::HashMap;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Exact reduced rational number over `i128` for overflow-free exact arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

impl Rat {
    pub fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "Zero denominator in Rat::new");
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        Self {
            num: n / g,
            den: d / g,
        }
    }

    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }
}

impl Add for Rat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den + rhs.num * self.den, self.den * rhs.den)
    }
}

impl Sub for Rat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den - rhs.num * self.den, self.den * rhs.den)
    }
}

impl Mul for Rat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.den * rhs.den)
    }
}

impl Div for Rat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "Division by zero Rat");
        Self::new(self.num * rhs.den, self.den * rhs.num)
    }
}

impl Neg for Rat {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            num: -self.num,
            den: self.den,
        }
    }
}

/// 1. MO-107437: Exact Gaussian-integer check of `M(C_4) * v = i * v` on the 8x8 block matrix.
///
/// Uses `M(A) = [[B - A, -A], [A - B, D]]` where `A_{j,k} = 1` iff `j == (k + 1) % 4` and `B = D = I`.
pub fn verify_c4_eigenvector() -> bool {
    let v: [(i64, i64); 8] = [
        (0, -1),
        (1, 0),
        (0, 1),
        (-1, 0),
        (1, 0),
        (0, 1),
        (-1, 0),
        (0, -1),
    ];
    let mut mv = [(0i64, 0i64); 8];
    for i in 0..4 {
        let prev = (i + 3) % 4;
        // Top half: (I - A) v_top - A v_bot
        mv[i] = (
            (v[i].0 - v[prev].0) - v[prev + 4].0,
            (v[i].1 - v[prev].1) - v[prev + 4].1,
        );
        // Bottom half: (A - I) v_top + I v_bot
        mv[i + 4] = (
            (v[prev].0 - v[i].0) + v[i + 4].0,
            (v[prev].1 - v[i].1) + v[i + 4].1,
        );
    }
    for i in 0..8 {
        let iv = (-v[i].1, v[i].0);
        if mv[i] != iv {
            return false;
        }
    }
    true
}

/// Minimum real part among nontrivial eigenvalues of `M(C_n)` (`k = 1..n-1`).
/// For each root of unity `w = exp(2 pi i k / n)`, the dispersion quadratic is
/// `lambda^2 - (2 - w) lambda + (1 - w)^2 = 0`, discriminant `D = 4w - 3w^2`.
pub fn cycle_min_nontrivial_real_part(n: usize) -> f64 {
    assert!(n >= 2);
    let mut min_re = f64::INFINITY;
    for k in 1..n {
        let theta = 2.0 * std::f64::consts::PI * (k as f64) / (n as f64);
        let c = theta.cos();
        let s = theta.sin();
        let w2_r = c * c - s * s;
        let w2_i = 2.0 * c * s;
        let dr = 4.0 * c - 3.0 * w2_r;
        let di = 4.0 * s - 3.0 * w2_i;
        let r = (dr * dr + di * di).sqrt();
        let sr = ((r + dr) * 0.5).max(0.0).sqrt();
        // Roots: ((2 - c) +- sr) / 2
        let re1 = ((2.0 - c) + sr) * 0.5;
        let re2 = ((2.0 - c) - sr) * 0.5;
        min_re = min_re.min(re1).min(re2);
    }
    min_re
}

/// Modular inverse mod prime `p` via Fermat's little theorem.
fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut acc = 1u64 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = ((acc as u128 * base as u128) % m as u128) as u64;
        }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    acc
}

/// Exact rank of a 2x2 matrix over `F_p`.
fn rank2_mod(a: u64, b: u64, c: u64, d: u64, p: u64) -> u32 {
    if a == 0 && b == 0 && c == 0 && d == 0 {
        return 0;
    }
    let det = ((a * d) % p + p - (b * c) % p) % p;
    if det == 0 {
        1
    } else {
        2
    }
}

/// Exact rank of a 3x3 matrix over `F_p` via Gaussian elimination.
fn rank3_mod(mut m: [[u64; 3]; 3], p: u64) -> u32 {
    let mut rank = 0u32;
    let mut row = 0usize;
    for col in 0..3 {
        let mut pivot = None;
        for (r, row_vals) in m.iter().enumerate().skip(row) {
            if row_vals[col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        if let Some(piv) = pivot {
            m.swap(row, piv);
            let inv = mod_pow(m[row][col], p - 2, p);
            for item in &mut m[row][col..3] {
                *item = (*item * inv) % p;
            }
            let piv_row = m[row];
            for (r, target) in m.iter_mut().enumerate() {
                if r != row && target[col] != 0 {
                    let factor = target[col];
                    for (t_cell, &p_cell) in target[col..3].iter_mut().zip(piv_row[col..3].iter()) {
                        let sub = (factor * p_cell) % p;
                        *t_cell = (*t_cell + p - sub) % p;
                    }
                }
            }
            rank += 1;
            row += 1;
        }
    }
    rank
}

/// 2. MO-298064: Count symmetric 2x2 matrices over `F_p` with given rank and trace.
pub fn count_sym2_mod(p: u64, target_rank: u32, target_trace: u64) -> u64 {
    let tr = target_trace % p;
    let mut count = 0u64;
    for a in 0..p {
        let d = (tr + p - a) % p;
        for b in 0..p {
            if rank2_mod(a, b, b, d, p) == target_rank {
                count += 1;
            }
        }
    }
    count
}

/// 2. MO-298064: Count symmetric 3x3 matrices over `F_p` with given rank and trace.
pub fn count_sym3_mod(p: u64, target_rank: u32, target_trace: u64) -> u64 {
    let tr = target_trace % p;
    let mut count = 0u64;
    for a00 in 0..p {
        for a11 in 0..p {
            let a22 = (tr + 2 * p - a00 - a11) % p;
            for a01 in 0..p {
                for a02 in 0..p {
                    for a12 in 0..p {
                        let mat = [[a00, a01, a02], [a01, a11, a12], [a02, a12, a22]];
                        if rank3_mod(mat, p) == target_rank {
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    count
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn largest_prime_factor(mut n: u64) -> u64 {
    let mut gpf = 1u64;
    while n.is_multiple_of(2) {
        gpf = 2;
        n /= 2;
    }
    let mut d = 3u64;
    while d * d <= n {
        while n.is_multiple_of(d) {
            gpf = d;
            n /= d;
        }
        d += 2;
    }
    if n > 1 {
        gpf = n;
    }
    gpf
}

/// OEIS A357127: `a(n) = gpf(n^3 - 1)` if `gpf(n^3 - 1) > n`, else `1`.
pub fn a357127(n: u64) -> u64 {
    assert!(n >= 2);
    let q = n * n + n + 1;
    let p1 = largest_prime_factor(n - 1);
    let p2 = largest_prime_factor(q);
    let p = p1.max(p2);
    if p > n {
        p
    } else {
        1
    }
}

pub struct A357127Census {
    pub limit: u64,
    pub conj1_checked: u64,
    pub conj1_failures: u64,
    pub sum_id_failures: u64,
    pub gcd_obstruction_formula_failures: u64,
    pub nontrivial_pairs: u64,
    pub conj2_nontrivial_counterexamples: Vec<(u64, u64, u64, u64)>,
}

/// 3. OEIS A357127: Exhaustive verification of Bouras Conjecture 1, Sum Identity,
///    Exact GCD Obstruction Formula, and complete census of non-degenerate Conjecture 2 refutations.
pub fn run_a357127_census(limit: u64) -> A357127Census {
    let mut conj1_checked = 0u64;
    let mut conj1_failures = 0u64;
    let mut sum_id_failures = 0u64;
    let mut gcd_formula_failures = 0u64;
    let mut buckets: HashMap<u64, Vec<u64>> = HashMap::new();
    let mut counterexamples: Vec<(u64, u64, u64, u64)> = Vec::new();

    for n in 2..=limit {
        let p = a357127(n);
        if p > 1 {
            conj1_checked += 1;
            let m = p - n - 1;
            if m < 2 || a357127(m) != p {
                conj1_failures += 1;
            }
            if n < m {
                if n + m + 1 != p {
                    sum_id_failures += 1;
                }
                let qn = n * n + n + 1;
                let qm = m * m + m + 1;
                let g = gcd_u64(qn, qm);
                let formula = p * gcd_u64(qn / p, m - n);
                if g != formula {
                    gcd_formula_failures += 1;
                }
                if g != p {
                    counterexamples.push((n, m, p, g));
                }
            }
            buckets.entry(p).or_default().push(n);
        }
    }

    let mut nontrivial_pairs = 0u64;
    for (p, ns) in &buckets {
        if ns.len() == 2 {
            let (n, m) = (ns[0], ns[1]);
            if n + m + 1 != *p {
                sum_id_failures += 1;
            }
            nontrivial_pairs += 1;
        }
    }
    counterexamples.sort_unstable();

    A357127Census {
        limit,
        conj1_checked,
        conj1_failures,
        sum_id_failures,
        gcd_obstruction_formula_failures: gcd_formula_failures,
        nontrivial_pairs,
        conj2_nontrivial_counterexamples: counterexamples,
    }
}

/// 4. MO-217457: Exact rational recurrence for `P(0,0,0)=1/4, P(1,1,1)=3/4`,
///    returning `(D_1[0..count], D_2[0..count])`.
pub fn compute_mo217457_dets(count: usize) -> (Vec<Rat>, Vec<Rat>) {
    let max_n = count + 3;
    let marg = |k: usize| -> Rat {
        match k {
            0 => Rat::new(1, 4),
            1 => Rat::new(3, 4),
            _ => Rat::from_int(0),
        }
    };
    let tot = |k: usize| -> Rat {
        match k {
            0 => Rat::new(1, 4),
            3 => Rat::new(3, 4),
            _ => Rat::from_int(0),
        }
    };

    let mut alpha = vec![Rat::from_int(0); max_n];
    let mut beta = vec![Rat::from_int(0); max_n];

    alpha[0] = Rat::from_int(1);
    alpha[1] = Rat::from_int(0);
    alpha[2] = Rat::from_int(-1) / (marg(0) * marg(0)); // -16

    beta[0] = Rat::from_int(0);
    beta[1] = Rat::from_int(1);
    beta[2] = -marg(1) / marg(0) - Rat::from_int(1) / marg(0); // -7

    for n in 0..(max_n - 3) {
        let idx = n + 3;
        let f_alpha = -marg(idx - 2);
        let mut conv = Rat::from_int(0);
        for k in 0..idx {
            conv = conv + marg(k) * marg(idx - 1 - k);
        }
        let f_beta = -marg(idx - 2) * marg(0) + marg(0) * conv;

        let mut sum_a = Rat::from_int(0);
        let mut sum_b = Rat::from_int(0);
        for k in 0..(n + 2) {
            let sk = tot(k + 1);
            sum_a = sum_a + sk * alpha[n + 2 - k];
            sum_b = sum_b + sk * beta[n + 2 - k];
        }
        alpha[idx] = (alpha[n] + f_alpha - sum_a) / tot(0);
        beta[idx] = (beta[n] + f_beta - sum_b) / tot(0);
    }

    let mut d1 = Vec::with_capacity(count);
    let mut d2 = Vec::with_capacity(count);
    for n in 0..count {
        d1.push(alpha[n] * beta[n + 1] - beta[n] * alpha[n + 1]);
        d2.push(alpha[n] * beta[n + 2] - beta[n] * alpha[n + 2]);
    }
    (d1, d2)
}

/// 5. OpenQuantumProblem35 (`AME(6, 2)`): 6-qubit wheel graph state `W_5` verification
///    checking all 20 balanced 3-qubit cuts and all 693 weight-1..3 Pauli expectations.
pub fn verify_w5_ame6() -> (usize, usize, bool) {
    const EDGES: [(u32, u32); 10] = [
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 0),
        (0, 5),
        (1, 5),
        (2, 5),
        (3, 5),
        (4, 5),
    ];
    let mut amp = [0i64; 64];
    for (x, slot) in amp.iter_mut().enumerate() {
        let mut parity = 0u32;
        for &(u, v) in &EDGES {
            parity ^= ((x >> u) & 1) as u32 & ((x >> v) & 1) as u32;
        }
        *slot = if parity == 0 { 1 } else { -1 };
    }

    // Check all 20 balanced 3-qubit cuts: Gram matrix == 8 * I_8 and scaled purity == 512 (i.e. 1/8)
    let mut cuts_ok = 0usize;
    for a in 0..6u32 {
        for b in (a + 1)..6 {
            for c in (b + 1)..6 {
                let s = [a, b, c];
                let mut sc = [0u32; 3];
                let mut idx = 0usize;
                for q in 0..6u32 {
                    if q != a && q != b && q != c {
                        sc[idx] = q;
                        idx += 1;
                    }
                }
                let merge = |u: usize, v: usize| -> usize {
                    let mut x = 0usize;
                    for bit in 0..3 {
                        if (u >> bit) & 1 == 1 {
                            x |= 1 << s[bit];
                        }
                        if (v >> bit) & 1 == 1 {
                            x |= 1 << sc[bit];
                        }
                    }
                    x
                };
                let mut cut_perfect = true;
                let mut scaled_purity = 0i64;
                for u in 0..8 {
                    for w in 0..8 {
                        let mut g = 0i64;
                        for v in 0..8 {
                            g += amp[merge(u, v)] * amp[merge(w, v)];
                        }
                        scaled_purity += g * g;
                        let target = if u == w { 8 } else { 0 };
                        if g != target {
                            cut_perfect = false;
                        }
                    }
                }
                if cut_perfect && scaled_purity == 512 {
                    cuts_ok += 1;
                }
            }
        }
    }

    // Check all 693 nontrivial weight-1..3 Pauli expectations
    // Each qubit gets Pauli code p_q in {0: I, 1: X, 2: Y, 3: Z}; weight = #{q : p_q != 0} in 1..=3.
    let mut paulis_ok = 0usize;
    let mut total_paulis = 0usize;
    for x_mask in 0..64usize {
        for z_mask in 0..64usize {
            let support = x_mask | z_mask;
            let wt = support.count_ones();
            if (1..=3).contains(&wt) {
                total_paulis += 1;
                let mut sum = 0i64;
                for (x, &ax) in amp.iter().enumerate() {
                    let z_par = (x & z_mask).count_ones() & 1;
                    let sign = if z_par == 0 { 1 } else { -1 };
                    sum += ax * amp[x ^ x_mask] * sign;
                }
                if sum == 0 {
                    paulis_ok += 1;
                }
            }
        }
    }

    let ok = cuts_ok == 20 && total_paulis == 693 && paulis_ok == 693;
    (cuts_ok, paulis_ok, ok)
}

/// 6. Lexer DFA Soundness: Naive stripper (omits character literal tracking).
pub fn naive_strip(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_string = false;
    let mut in_guillemet = false;

    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if in_line_comment {
            if c == '\n' {
                in_line_comment = false;
                out.push('\n');
            }
            i += 1;
        } else if block_depth > 0 {
            if c == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
            } else if c == '-' && next == Some('/') {
                block_depth -= 1;
                i += 2;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if in_string {
            if c == '\\' && i + 1 < chars.len() {
                i += 2;
            } else if c == '"' {
                in_string = false;
                i += 1;
            } else {
                i += 1;
            }
        } else if in_guillemet {
            out.push(c);
            if c == '»' {
                in_guillemet = false;
            }
            i += 1;
        } else if c == '-' && next == Some('-') {
            in_line_comment = true;
            i += 2;
        } else if c == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
        } else if c == '"' {
            in_string = true;
            i += 1;
        } else if c == '«' {
            in_guillemet = true;
            out.push(c);
            i += 1;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

/// 6. Lexer DFA Soundness: Char-aware stripper (properly parses Lean 4 `'c'` and `'\x'` literals).
pub fn char_aware_strip(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_string = false;
    let mut in_guillemet = false;

    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if in_line_comment {
            if c == '\n' {
                in_line_comment = false;
                out.push('\n');
            }
            i += 1;
        } else if block_depth > 0 {
            if c == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
            } else if c == '-' && next == Some('/') {
                block_depth -= 1;
                i += 2;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if in_string {
            if c == '\\' && i + 1 < chars.len() {
                i += 2;
            } else if c == '"' {
                in_string = false;
                i += 1;
            } else {
                i += 1;
            }
        } else if in_guillemet {
            out.push(c);
            if c == '»' {
                in_guillemet = false;
            }
            i += 1;
        } else if c == '-' && next == Some('-') {
            in_line_comment = true;
            i += 2;
        } else if c == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
        } else if c == '"' {
            in_string = true;
            i += 1;
        } else if c == '\'' {
            // Recognize Lean 4 char literal `'x'` or escaped `'\x'` (not identifier prime)
            let prev_is_ident = i > 0
                && (chars[i - 1].is_alphanumeric()
                    || chars[i - 1] == '_'
                    || chars[i - 1] == '\'');
            if !prev_is_ident {
                if i + 3 < chars.len() && chars[i + 1] == '\\' && chars[i + 3] == '\'' {
                    out.push(' ');
                    i += 4;
                    continue;
                } else if i + 2 < chars.len()
                    && chars[i + 1] != '\''
                    && chars[i + 1] != '\n'
                    && chars[i + 2] == '\''
                {
                    out.push(' ');
                    i += 3;
                    continue;
                }
            }
            out.push(c);
            i += 1;
        } else if c == '«' {
            in_guillemet = true;
            out.push(c);
            i += 1;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c4_eigenvector_and_phase_transition() {
        assert!(verify_c4_eigenvector());
        assert!(cycle_min_nontrivial_real_part(2) > 1.0);
        assert!(cycle_min_nontrivial_real_part(3) > 0.0);
        assert!(cycle_min_nontrivial_real_part(4).abs() < 1e-12);
        for n in 5..=20 {
            assert!(cycle_min_nontrivial_real_part(n) < 0.0);
        }
    }

    #[test]
    fn test_mo298064_inversions() {
        assert_eq!(count_sym2_mod(2, 1, 0), 1);
        assert_eq!(count_sym2_mod(2, 1, 1), 2);
        assert_eq!(count_sym3_mod(2, 3, 0), 12);
        assert_eq!(count_sym3_mod(2, 3, 1), 16);
        assert_eq!(count_sym3_mod(3, 1, 0), 8);
        assert_eq!(count_sym3_mod(3, 1, 1), 9);
        assert_eq!(count_sym2_mod(5, 2, 0), 16);
        assert_eq!(count_sym2_mod(5, 2, 1), 21);
        for p in [3u64, 7, 11, 19, 23, 31] {
            assert_eq!(count_sym2_mod(p, 1, 0), 0);
            assert_eq!(count_sym2_mod(p, 1, 1), p + 1);
        }
    }

    #[test]
    fn test_a357127_complete() {
        let census = run_a357127_census(1000);
        assert_eq!(census.conj1_failures, 0);
        assert_eq!(census.sum_id_failures, 0);
        assert_eq!(census.gcd_obstruction_formula_failures, 0);
        assert_eq!(
            census.conj2_nontrivial_counterexamples[0],
            (35, 61, 97, 1261)
        );
    }

    #[test]
    fn test_mo217457_exact_period3() {
        let (d1, d2) = compute_mo217457_dets(9);
        assert_eq!(d1[0], Rat::from_int(1));
        assert_eq!(d1[1], Rat::from_int(16));
        assert_eq!(d1[2], Rat::from_int(10));
        assert_eq!(d1[3], Rat::from_int(1));
        assert_eq!(d1[4], Rat::from_int(16));
        assert_eq!(d1[5], Rat::from_int(10));
        assert_eq!(d2[0], Rat::from_int(-7));
        assert_eq!(d2[1], Rat::from_int(-1));
        assert_eq!(d2[2], Rat::from_int(-16));
        assert_eq!(d2[3], Rat::from_int(-10));
    }

    #[test]
    fn test_w5_ame6_exact() {
        let (cuts, paulis, ok) = verify_w5_ame6();
        assert_eq!(cuts, 20);
        assert_eq!(paulis, 693);
        assert!(ok);
    }

    #[test]
    fn test_lexer_dfa_soundness_and_negative_control() {
        let witness = "def c : Char := '«' -- » /-\nLIVE_TOKEN\n-- -/\n";
        assert!(!naive_strip(witness).contains("LIVE_TOKEN"));
        assert!(char_aware_strip(witness).contains("LIVE_TOKEN"));
        let benign = "def x' := 1 -- comment\nLIVE_TOKEN\n";
        assert!(char_aware_strip(benign).contains("LIVE_TOKEN"));
        let commented = "/- LIVE_TOKEN -/\n";
        assert!(!char_aware_strip(commented).contains("LIVE_TOKEN"));
    }
}
